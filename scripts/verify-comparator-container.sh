#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# A cold project build inside the container, backed by the pinned dependency cache.
# The Docker host must allow nested user namespaces and mounts. Lake still uses bwrap.
if [[ ! -d .lake/packages/mathlib ]]; then
    echo 'First provision this checkout with lake exe cache get.' >&2
    exit 2
fi
lean_prefix=$(lean --print-prefix)
image=moments-comparator-local
# Use the local Unix Docker daemon for the source stream.
unset DOCKER_CONTEXT DOCKER_HOST DOCKER_TLS DOCKER_TLS_VERIFY DOCKER_CERT_PATH
socket=${MOMENTS_DOCKER_SOCKET:-/var/run/docker.sock}
if [[ "$socket" != /* || ! -S "$socket" ]]; then
    echo 'A local Unix Docker socket is required.' >&2
    exit 2
fi
docker_local=(docker --host "unix://$socket")
"${docker_local[@]}" build -t "$image" -f comparators/Dockerfile comparators
tar --exclude=./.git --exclude=./.lake/build --exclude=./.lake/release-verification \
    --exclude=./__pycache__ -cf - . |
    "${docker_local[@]}" run --rm -i --network none \
        --security-opt seccomp=unconfined \
        --security-opt apparmor=unconfined \
        --security-opt systempaths=unconfined \
        --mount "type=bind,src=$lean_prefix,dst=/opt/lean,readonly" \
        --workdir /project \
        --env PATH=/opt/lean/bin:/usr/bin:/bin \
        "$image" bash -c '
            set -euo pipefail
            tar --no-same-owner -xf -
            scripts/verify-comparator.sh "$@"
        ' bash "$@"
