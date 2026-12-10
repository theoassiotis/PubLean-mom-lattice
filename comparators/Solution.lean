import Moments.UnitaryMoments
import Moments.TableauContent
import Moments.Section4Splines
import Moments.TrapezoidSplineExpression
import Moments.VandermondeSlice
import Moments.HankelDerivatives
import Moments.KernelBoundary
import Moments.SliceDensityFourier
import Mathlib.Analysis.Asymptotics.Lemmas
import Moments.PaperStatements
import Moments.TableauCounting
import Moments.BoundedChamberInterior
import Moments.LatticeEstimate
import Moments.Section4PaperFormulas
import Moments.Section4Fourier
import Moments.HankelRealNonzero
import Moments.Section4Correspondence

/-! Proof consumers of the production declarations. -/

set_option autoImplicit false

namespace Moments.ComparatorChecks

open Set Finset MeasureTheory Asymptotics Filter
open ContinuousGT Pyramid Splines Slices Hankel
open scoped Classical Pointwise
noncomputable section

theorem main_asymptotic (k β : ℕ) (hk : 0 < k) (hβ : 0 < β) :
    0 < Lattice.leadingCoefficient k β hβ ∧
    (fun N : ℕ => Analytic.moment N k β -
      Lattice.leadingCoefficient k β hβ * (N : ℝ) ^ (k^2 * β^2 - k + 1))
      =O[atTop] (fun N : ℕ => (N : ℝ) ^ (k^2 * β^2 - k)) := by
  exact Analytic.theorem1_1_positive k β hk hβ

theorem moment_tableaux (N k β : ℕ) (hβ : 0 < β) :
    Analytic.moment N k β = (Nat.card (Tableaux.ContentRect N k β) : ℝ) := by
  simpa only [Nat.card_eq_fintype_card] using (Analytic.proposition_2_7 hβ N)

theorem moment_patterns (N k β : ℕ) (hβ : 0 < β) :
    Analytic.moment N k β = (Nat.card (GT N k β) : ℝ) := by
  simpa only [Nat.card_eq_fintype_card] using (Analytic.momentCountIdentity hβ N)

theorem moment_arrays (N k β : ℕ) (hβ : 0 < β) :
    Analytic.moment N k β = (Nat.card (Arrays N k β) : ℝ) := by
  simpa only [Nat.card_eq_fintype_card] using (Analytic.proposition_2_12 hβ N)

theorem coordinate_bijection (N k β : ℕ) :
    ∃ e : GT N k β ≃ Arrays N k β,
      (∀ p, (e p).val.val = extract ((k : ℤ) * β) p.val.val) ∧
      (∀ x, (e.symm x).val.val = restore ((k : ℤ) * β) N x.val.val) := by
  exact ⟨gtArrayEquiv N k β, fun _ => rfl, fun _ => rfl⟩

theorem pattern_array_count (N k β : ℕ) :
    Nat.card (GT N k β) = Nat.card (Arrays N k β) := by
  simpa only [Nat.card_eq_fintype_card] using (count_eq N k β)

theorem paper_constraints_forward (N k β : ℕ) (p : GT N k β) :
    ∀ l : ℕ, 1 ≤ l → l ≤ k/2 →
      northwest (extract (k*β) p.val.val) (2*l*β) = (l*β*N : ℕ) ∧
      southeast (k*β) (extract (k*β) p.val.val) (2*l*β) = (l*β*N : ℕ) := by
  exact Moments.constraints_forward N k β p

theorem paper_constraints_backward (N k β : ℕ) (x : Arrays N k β) :
    ∀ j : ℕ, 1 ≤ j → j ≤ k →
      rowSum (restore (k*β) N x.val.val) (2*j*β) = (N*j*β : ℕ) := by
  exact Moments.constraints_backward N k β x

theorem paper_even_middle (k β : ℕ) (hk : Even k) (x : Data) :
    northwest x (2*((k/2:ℕ):ℤ)*β) = southeast (k*β) x (2*((k/2:ℕ):ℤ)*β) := by
  exact Moments.even_middle k β hk x

theorem paper_one_constraints_vacuous (N β : ℕ) (x : Data) :
    ∀ l : ℕ, 1 ≤ l → l ≤ 1/2 →
      northwest x (2*l*β) = (l*β*N : ℕ) ∧
      southeast (1*β) x (2*l*β) = (l*β*N : ℕ) := by
  exact Moments.one_constraints_vacuous N β x

theorem paper_top_row_constraint (N k β : ℕ) (p : Pattern ((k : ℤ) * β) N) :
    rowSum p.val (2 * (k : ℤ) * β) = (N * k * β : ℕ) := by
  exact Moments.top_row_constraint N k β p

theorem paper_last_block_constraint (N k β : ℕ) (hk : 0 < k)
    (T : Tableaux.Rect (k * β) N)
    (h : ∀ j : Fin k, j.val + 1 < k →
      T.blockContent (2 * j.val * β) (2 * (j.val + 1) * β) = N * β) :
    T.blockContent (2 * (k - 1) * β) (2 * k * β) = N * β := by
  exact Tableaux.last_block_constraint N k β hk T h

theorem lattice_count (N k β : ℕ) (hN : 0 < N) (hβ : 0 < β) :
    Nat.card (Arrays N k β) =
      Nat.card {z : Lattice.Free k β hβ → ℤ //
        (fun i => (z i : ℝ)) ∈ (N : ℝ) • Lattice.region k β hβ} := by
  exact Lattice.equation_6 N k β hN hβ

theorem lattice_error (k β : ℕ) (hk : 0 < k) (hβ : 0 < β) :
    (fun N : ℕ => (Nat.card {z : Lattice.Free k β hβ → ℤ //
      (fun i => (z i : ℝ)) ∈ (N : ℝ) • Lattice.region k β hβ} : ℝ) -
      (volume ((N : ℝ) • Lattice.region k β hβ)).toReal)
      =O[atTop] (fun N : ℕ => (N : ℝ) ^ (k^2 * β^2 - k)) := by
  exact Analytic.latticeEstimate k β hk hβ

theorem even_coefficient (l β : ℕ) (hβ : 0<β) :
    Lattice.leadingCoefficient (2*l) β hβ =
      ∫ a : CutRows (2*l) β hβ,
        if (∀ s,UnitChamber (a s)) then ∏ b : Fin (2*l),evenBlockKernel l β hβ a b else 0
        ∂Measure.pi (fun s => chainRowMeasure (2*l) β hβ
          (Chain.cutLevel (2*l) (2*β) (by omega) s)) := by
  exact Pyramid.proposition_4_1_even l β hβ

theorem block_coefficient (k β : ℕ) (hβ : 0<β) :
    Lattice.leadingCoefficient k β hβ =
      ∫ a : CutRows k β hβ,
        if (∀ s,UnitChamber (a s)) then ∏ b : Fin k,gtBlockKernel k β hβ a b else 0
        ∂Measure.pi (fun s => chainRowMeasure k β hβ (Chain.cutLevel k (2*β) (by omega) s)) := by
  exact Pyramid.proposition_4_1 k β hβ

theorem interior_coefficient (k β : ℕ) (hβ : 0 < β) :
    Lattice.leadingCoefficient k β hβ =
      ∫ a : CutRows k β hβ,
        if (∀ s,a s ∈ interior {y | UnitChamber y}) then ∏ b : Fin k,gtBlockKernel k β hβ a b else 0
        ∂Measure.pi (fun s => chainRowMeasure k β hβ (Chain.cutLevel k (2*β) (by omega) s)) := by
  exact Pyramid.proposition_4_1_interior k β hβ

theorem spline_coefficient (k β : ℕ) (hβ : 0<β) :
    Lattice.leadingCoefficient k β hβ =
      ∫ a : CutRows k β hβ,
        if (∀ s,UnitChamber (a s)) then ∏ b : Fin k,splineBlockKernel k β hβ a b else 0
        ∂Measure.pi (fun s => chainRowMeasure k β hβ
          (Chain.cutLevel k (2*β) (Nat.mul_pos (Nat.succ_pos 1) hβ) s)) := by
  exact Pyramid.leadingCoefficient_eq_splineIntegral k β hβ

theorem cube_coefficient (β : ℕ) (hβ : 0<β) :
    Lattice.leadingCoefficient 2 β hβ=
      (∫ z : Row ((2*β-1)+1),cubeVandermonde ((2*β-1)+1) z
        ∂sumMeasure (2*β-1) (β:ℝ)) /
          ((((2*β-1)+1).factorial:ℝ)*(gtNormalizer ((2*β-1)+1))^2) := by
  exact Pyramid.leadingCoefficient_two_cube_vandermonde β hβ

theorem gt_vandermonde {n : ℕ} (z : Row (n + 1)) (hz : Chamber z) :
    gtVolume z = (Matrix.vandermonde z).det /
      (∏ j : Fin (n + 1), (j.val.factorial : ℝ)) := by
  exact gtVolume_vandermonde z hz

theorem trapezoid_splines {m d : ℕ} (hm : 0<m) (z : Row (m+(d+1)+1)) (hz : StrictMono z)
    (a : Row m) (ha : Chamber a) :
    trapezoidVolume (m := m) (d := d+1) z a =
      spanProduct z (d+2)/(((d+2).factorial : ℝ)^m *
          ∏ j : Fin (d+2), (j.val.factorial : ℝ))*
        Matrix.det (fun i j : Fin m => bSpline
          (fun k : Fin (d+3) => z ⟨i.val+k.val,by have := i.isLt; have := k.isLt; omega⟩) (a j)) := by
  exact Splines.equation_9 hm z hz a ha

theorem fourier_coefficient (β : ℕ) (hβ : 0<β) :
    (Lattice.leadingCoefficient 2 β hβ:ℂ)=
      (∫ u : ℝ,Complex.exp ((((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)*(β:ℂ))*
        Hankel.hankelDet (2*β) ((((2 * Real.pi * u : ℝ) : ℂ) * Complex.I))) /
          (gtNormalizer (2*β):ℂ)^2 := by
  exact Pyramid.leadingCoefficient_two_fourier β hβ

theorem hankel_entries (n : ℕ) (t : ℂ) :
    hankelDet n t=Matrix.det (fun i j : Fin n =>
      iteratedDeriv ((i.val+1)+(j.val+1)-2) g t) := by
  exact Hankel.hankelDet_paper_matrix n t

theorem painleve_complex (β : ℕ) (hβ : 0<β) (t : ℂ) (hd : hankelDet (2*β) t≠0) :
    (t*deriv (deriv (sigma (2*β))) t)^2=
      (sigma (2*β) t+(4*(β:ℂ)-t)*deriv (sigma (2*β)) t)^2-
        4*(deriv (sigma (2*β)) t)^2*
          ((2*(β:ℂ))^2-sigma (2*β) t+t*deriv (sigma (2*β)) t) := by
  exact Hankel.section4_painleve β hβ t hd

theorem painleve_real (β : ℕ) (hβ : 0 < β) (t : ℝ) :
    ((t : ℂ) * deriv (deriv (sigma (2 * β))) (t : ℂ))^2 =
      (sigma (2 * β) (t : ℂ) + (4 * (β : ℂ) - (t : ℂ)) *
        deriv (sigma (2 * β)) (t : ℂ))^2 -
      4 * (deriv (sigma (2 * β)) (t : ℂ))^2 *
        ((2 * (β : ℂ))^2 - sigma (2 * β) (t : ℂ) +
          (t : ℂ) * deriv (sigma (2 * β)) (t : ℂ)) := by
  exact Hankel.section4_painleve_real β hβ t

theorem fourier_absolute_integrability (β : ℕ) (hβ : 0 < β) :
    Integrable (fun u : ℝ =>
      Complex.exp (fourierParameter u * (β : ℂ)) * hankelDet (2 * β) (fourierParameter u)) := by
  have h := hankelDet_fourier_integrable (n := 2 * β) (by omega)
  have hphase : Continuous (fun u : ℝ => Complex.exp (fourierParameter u * (β : ℂ))) :=
    (fourierParameter_continuous.mul continuous_const).cexp
  apply h.mono (hphase.aestronglyMeasurable.mul h.aestronglyMeasurable)
  filter_upwards [] with u
  simp only [Pi.mul_apply, norm_mul, Complex.norm_exp]
  have hre : (fourierParameter u * (β : ℂ)).re = 0 := by
    simp [fourierParameter, Complex.mul_re]
  simp [hre]

#print axioms main_asymptotic
#print axioms moment_tableaux
#print axioms moment_patterns
#print axioms moment_arrays
#print axioms coordinate_bijection
#print axioms pattern_array_count
#print axioms paper_constraints_forward
#print axioms paper_constraints_backward
#print axioms paper_even_middle
#print axioms paper_one_constraints_vacuous
#print axioms paper_top_row_constraint
#print axioms paper_last_block_constraint
#print axioms lattice_count
#print axioms lattice_error
#print axioms even_coefficient
#print axioms block_coefficient
#print axioms interior_coefficient
#print axioms spline_coefficient
#print axioms cube_coefficient
#print axioms gt_vandermonde
#print axioms trapezoid_splines
#print axioms fourier_coefficient
#print axioms hankel_entries
#print axioms painleve_complex
#print axioms painleve_real
#print axioms fourier_absolute_integrability

end
end Moments.ComparatorChecks
