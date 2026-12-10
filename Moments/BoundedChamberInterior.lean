import Moments.PyramidStrictCuts
import Moments.PyramidConstraintRows

namespace Moments.Slices
open Set MeasureTheory
noncomputable section

/-- On any positive-dimensional sum slice, a fixed coordinate level is null. -/
theorem sumMeasure_coordinate_null {r : ℕ} (hr : 0 < r) (c a : ℝ)
    (i : Fin (r + 1)) : sumMeasure r c {x | x i = a} = 0 := by
  let L : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i : (Fin (r + 1) → ℝ) →ₗ[ℝ] ℝ).comp (embedLinear r)
  let j : Fin (r + 1) := if i = 0 then 1 else 0
  have hij : i ≠ j := by
    dsimp [j]
    split_ifs with h
    · rw [h]
      have hv : (1 : Fin (r + 1)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < r+1)]
      intro he
      exact Nat.zero_ne_one ((congrArg Fin.val he).trans hv)
    · exact h
  let w : Fin (r + 1) → ℝ := Pi.single i 1 - Pi.single j 1
  have hw : ∑ t,w t = 0 := by simp [w,Finset.sum_sub_distrib]
  have hL : L ≠ 0 := by
    intro h
    have he := congrArg (fun F : (Fin r → ℝ) →ₗ[ℝ] ℝ => F (fun t => w t.castSucc)) h
    change embed r 0 (fun t => w t.castSucc) i = 0 at he
    rw [embed_restrict w hw] at he
    norm_num [w,Pi.single_apply,hij,hij.symm] at he
  rw [sumMeasure, Measure.map_apply (embed_continuous r c).measurable
    (isClosed_eq (continuous_apply i) continuous_const).measurableSet]
  have he : embed r c ⁻¹' {x | x i = a} = {u | L u = a - embed r c 0 i} := by
    ext u
    have hi := congrFun (embed_affine r c u) i
    simp only [Pi.add_apply] at hi
    change embed r c u i = a ↔ embedLinear r u i = a - embed r c 0 i
    constructor <;> intro h <;> linarith
  rw [he]
  exact linear_fiber_null L hL _

end
end Moments.Slices

namespace Moments.Pyramid
open Set MeasureTheory ContinuousGT
open scoped Classical
noncomputable section

private theorem selected_coordinate_null (k β : ℕ) (hβ : 0 < β)
    (s : Lattice.Diagonal k) (i : Fin (rowLength (k*β) (selectedLevel k β hβ s).val.val))
    (c : ℝ) : rowSliceMeasure k β hβ (selectedLevel k β hβ s) {x | x i = c} = 0 := by
  let n := rowLength (k*β) (selectedLevel k β hβ s).val.val - 1
  have hlen : 2 ≤ rowLength (k*β) (selectedLevel k β hβ s).val.val := by
    rw [selected_rowLength]
    have hs := Lattice.diagonal_range s
    have hmin : 0 < min (s.val+1) (k-(s.val+1)) := lt_min (by omega) (by omega)
    have hm := Nat.mul_pos hmin hβ
    omega
  have hn : rowLength (k*β) (selectedLevel k β hβ s).val.val = n+1 := (Nat.sub_add_cancel (show 1 ≤ rowLength (k*β)
    (selectedLevel k β hβ s).val.val by omega)).symm
  have hnpos : 0 < n := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide) hlen)
  let i' : Fin (n+1) := Fin.cast hn i
  have h := Slices.sumMeasure_coordinate_null hnpos (Lattice.weight k β s : ℝ) c i'
  rw [← rowSliceMeasure_selected_map k β hβ s hn,
    Measure.map_apply (castRow_continuous hn).measurable
      (isClosed_eq (continuous_apply i') continuous_const).measurableSet] at h
  have he : castRow hn ⁻¹' {x | x i' = c} = {x | x i = c} := by
    ext x
    simp [castRow,i']
  rwa [he] at h

private theorem mem_unitChamber_interior {n : ℕ} {x : Row n} (hx : StrictMono x)
    (hb : ∀ i,0 < x i ∧ x i < 1) : x ∈ interior {y | UnitChamber y} := by
  let U : Set (Row n) := {y | (∀ i j,i < j → y i < y j) ∧ ∀ i,0 < y i ∧ y i < 1}
  have hU : IsOpen U := by
    change IsOpen ({y : Row n | ∀ i j,i < j → y i < y j} ∩ {y | ∀ i,0 < y i ∧ y i < 1})
    apply IsOpen.inter
    · simp only [Set.ofPred_forall]
      apply isOpen_iInter_of_finite
      intro i
      apply isOpen_iInter_of_finite
      intro j
      by_cases hij : i < j
      · have ho : IsOpen {y : Row n | y i < y j} :=
          isOpen_lt (continuous_apply i) (continuous_apply j)
        let : Nonempty (i < j) := ⟨hij⟩
        simpa only [Set.iInter_const] using ho
      · simp [hij]
    · simp only [Set.ofPred_forall]
      apply isOpen_iInter_of_finite
      intro i
      exact (isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU.mem_nhds ⟨hx,hb⟩)
    (fun y hy => ⟨(show StrictMono y from hy.1).monotone, fun i => ⟨(hy.2 i).1.le,(hy.2 i).2.le⟩⟩))

private theorem selected_ae_interior (k β : ℕ) (hβ : 0 < β) (s : Lattice.Diagonal k) :
    ∀ᵐ x ∂rowSliceMeasure k β hβ (selectedLevel k β hβ s),
      UnitChamber x → x ∈ interior {y | UnitChamber y} := by
  have hn (c : ℝ) : ∀ᵐ x ∂rowSliceMeasure k β hβ (selectedLevel k β hβ s), ∀ i,x i ≠ c :=
    ae_all_iff.mpr (fun i => (measure_eq_zero_iff_ae_notMem).mp (selected_coordinate_null k β hβ s i c))
  filter_upwards [rowSliceMeasure_selected_ae_strict k β hβ s, hn 0, hn 1] with x hx h0 h1 hb
  exact mem_unitChamber_interior (hx hb.1) (fun i =>
    ⟨lt_of_le_of_ne (hb.2 i).1 (h0 i).symm,lt_of_le_of_ne (hb.2 i).2 (h1 i)⟩)

private theorem row_ae_interior (k β : ℕ) (hβ : 0 < β) (r : Level (k*β))
    (hr : ∃ s : Lattice.Diagonal k,selectedLevel k β hβ s=r) :
    ∀ᵐ x ∂rowSliceMeasure k β hβ r, UnitChamber x → x ∈ interior {y | UnitChamber y} := by
  obtain ⟨s,hs⟩ := hr
  subst r
  exact selected_ae_interior k β hβ s

/-- Remark 4.2 for the bounded cut chambers. The endpoint faces at zero
and one, as well as ties, are null for the actual constrained measures. -/
theorem proposition_4_1_interior (k β : ℕ) (hβ : 0 < β) :
    Lattice.leadingCoefficient k β hβ =
      ∫ a : CutRows k β hβ,
        if (∀ s,a s ∈ interior {y | UnitChamber y}) then ∏ b : Fin k,gtBlockKernel k β hβ a b else 0
        ∂Measure.pi (fun s => chainRowMeasure k β hβ (Chain.cutLevel k (2*β) (by omega) s)) := by
  rw [proposition_4_1]
  apply integral_congr_ae
  have ha : ∀ᵐ a : CutRows k β hβ ∂Measure.pi (fun s => chainRowMeasure k β hβ
      (Chain.cutLevel k (2*β) (Nat.mul_pos (Nat.succ_pos 1) hβ) s)), ∀ s,UnitChamber (a s) →
        a s ∈ interior {y | UnitChamber y} := by
    apply ae_all_iff.mpr
    intro s
    exact (Measure.quasiMeasurePreserving_eval (fun j => chainRowMeasure k β hβ
      (Chain.cutLevel k (2*β) (Nat.mul_pos (Nat.succ_pos 1) hβ) j)) s).ae
      (row_ae_interior k β hβ _ ⟨s,(chainLevel_cut k β hβ s).symm⟩)
  filter_upwards [ha] with a ha
  have h : (∀ s,UnitChamber (a s)) ↔ ∀ s,a s ∈ interior {y | UnitChamber y} :=
    ⟨fun hb s => ha s (hb s),fun hb s => interior_subset (hb s)⟩
  simp only [h]

end
end Moments.Pyramid
