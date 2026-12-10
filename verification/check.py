"""Validate the source snapshot, dependency closure and statement contracts."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
import tomllib

from lean_lex import self_test, spans, token_hash

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def load(name):
    return json.loads((ROOT / name).read_text())

def payload():
    return {p.relative_to(ROOT).as_posix(): p for p in ROOT.rglob('*')
            if p.is_file() and not any(x in {'.lake', '.git', '__pycache__'}
                                     for x in p.relative_to(ROOT).parts)}

def validate():
    self_test()
    expected = {}
    for line in (ROOT / 'verification/files.sha256').read_text().splitlines():
        digest, name = line.split('  ', 1)
        path = ROOT / name
        assert re.fullmatch(r'[0-9a-f]{64}', digest)
        assert path.resolve().is_relative_to(ROOT) and path.is_file() and not path.is_symlink(), name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        assert name not in expected, name
        expected[name] = digest
    actual = payload()
    assert set(actual) == set(expected) | {'verification/files.sha256'}, sorted(set(actual) ^ set(expected))
    assert not (ROOT / '.github').exists()
    for p in ROOT.rglob('*'):
        if '.lake' not in p.relative_to(ROOT).parts:
            assert not p.is_symlink(), p
    sources = load('verification/lean-sources.json')
    assert set(sources) == {n for n in actual if n.endswith('.lean')}
    holes = []
    modules = {}
    config = tomllib.loads((ROOT / 'lakefile.toml').read_text())
    for lib in config['lean_lib']:
        name, src = lib['name'], lib.get('srcDir', '.')
        for path in (ROOT / src).rglob('*.lean'):
            rel = path.relative_to(ROOT / src)
            if rel.parts[0] == name or rel == Path(name + '.lean'):
                modules['.'.join(rel.with_suffix('').parts)] = path
    for name, info in sources.items():
        text = actual[name].read_text()
        assert hashlib.sha256(actual[name].read_bytes()).hexdigest() == info['sha256'], name
        assert token_hash(text) == info['executable_token_sha256'], name
        for kind, word in spans(text):
            if kind == 'identifier' and word in {'sorry', 'admit', 'sorryAx', 'axiom'}:
                holes.append((name, word))
        # Only lexical import commands are scanned, leaving strings/comments intact.
        code = ''.join(s if k != 'comment' else ' ' for k, s in spans(text))
        for module in re.findall(r'^import (\S+)', code, re.M):
            if module.startswith(('Moments', 'QICLean')) or module in {'Solution', 'Challenge'}:
                assert module in modules, (name, module)
    assert len(holes) == 26 and all(p == 'comparators/Challenge.lean' and w == 'sorry' for p, w in holes), holes
    lock = load('lake-manifest.json')
    assert all(p['type'] == 'git' and re.fullmatch('[0-9a-f]{40}', p['rev'])
               and p['url'].startswith('https://github.com/') for p in lock['packages'])
    public = {p['name']: (p['url'], p['rev']) for p in lock['packages']}
    source = load('verification/source.json')
    assert public == {p['name']: (p['url'], p['rev']) for p in source['external_packages']}
    assert (ROOT / 'lean-toolchain').read_text().strip() == source['lean']
    assert config['defaultTargets'] == ['Moments']
    assert next(p for p in config['lean_lib'] if p['name']=='QICLean')['srcDir'] == 'vendor/QICLean'
    assert len(list((ROOT/'vendor/QICLean/QICLean').rglob('*.lean'))) == 71
    assert (ROOT/'vendor/QICLean/LICENSE').is_file()
    ledger = load('verification/statements.json')['statements']
    names = {s['declaration'] for s in ledger}
    assert len(names) == 26
    for c in ['comparator.json', 'lean4lean.json']:
        cfg = load('comparators/' + c)
        assert set(cfg['theorem_names']) == names and len(cfg['theorem_names']) == 26
        assert set(cfg['permitted_axioms']) == ALLOWED and not cfg.get('definition_names')
        assert (cfg['challenge_module'], cfg['solution_module']) == ('Challenge', 'Solution')
    for file in ['comparators/Challenge.lean', 'comparators/Solution.lean']:
        text = (ROOT/file).read_text()
        signatures = re.findall(r'(?ms)^theorem .*?(?= := by\n)', text)
        assert len(signatures) == 26
        for signature, statement in zip(signatures, ledger):
            assert token_hash(signature) == statement['signature_token_sha256'], file
    parts = []
    for name in sorted(sources):
        if name != 'verification/Check.lean':
            parts.append(name + '  ' + sources[name]['executable_token_sha256'] + '\n')
    assert hashlib.sha256(''.join(parts).encode()).hexdigest() == source['mathematical_source_sha256']
    for name, p in actual.items():
        if p.suffix == '.md':
            for link in re.findall(r'\]\(([^ )]+)\)', p.read_text()):
                if '://' not in link and not link.startswith('#'):
                    assert (p.parent/link.split('#')[0]).exists(), (name,link)
    print(f'Snapshot verified: {len(actual)} files, {len(sources)} Lean files, 26 statement contracts.')
    print('Import closure, public pins, vendored licences and isolated challenge placeholders checked.')

def axiom_log(path):
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",Path(path).read_text(),re.S)
    found = {}
    for name, values in reports:
        found[name] = {a.strip() for a in values.split(',') if a.strip()}
        assert found[name] <= ALLOWED, (name,found[name])
    needed = {s['declaration'] for s in load('verification/statements.json')['statements']}
    assert needed <= set(found), sorted(needed-set(found))
    print('All 26 required axiom reports use only the permitted axioms.')

if __name__ == '__main__':
    if not __debug__:
        sys.exit('Run without Python optimization so all checks execute.')
    parser = argparse.ArgumentParser()
    parser.add_argument('--axiom-log')
    options = parser.parse_args()
    validate()
    if options.axiom_log:
        axiom_log(options.axiom_log)
