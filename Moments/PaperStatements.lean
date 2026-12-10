import Moments.BumpGamburd
import Moments.TableauCounting

namespace Moments.Analytic

/-- Proposition 2.7. `ContentRect` uses zero-based labels, with the block
correspondence proved by `Tableaux.paper_block_labels`. -/
theorem proposition_2_7 {k β : ℕ} (hβ : 0 < β) (N : ℕ) :
    moment N k β = (Fintype.card (Tableaux.ContentRect N k β) : ℝ) := by
  rw [Tableaux.content_count_eq]
  exact momentCountIdentity hβ N

end Moments.Analytic

namespace Moments

/-- The final pattern sum in Remark 2.9 follows from the rectangular top. -/
theorem top_row_constraint (N k β : ℕ) (p : Pattern ((k : ℤ) * β) N) :
    rowSum p.val (2 * (k : ℤ) * β) = (N * k * β : ℕ) := by
  have h := p.upper_sum (show (0 : ℤ) ≤ N by positivity)
    (show (0 : ℤ) ≤ 0 by rfl) (show (0 : ℤ) ≤ (k : ℤ) * β by positivity)
  simp only [sub_zero, northwest, Finset.Icc_eq_empty_of_lt (by decide : (0 : ℤ) < 1),
    Finset.sum_empty, add_zero] at h
  push_cast
  rw [show 2 * (k : ℤ) * β = 2 * ((k : ℤ) * β) by ring, h]
  ring

end Moments

namespace Moments.Tableaux

/-- The tableau form of Remark 2.9. The last block's count follows from
all the earlier blocks and the total number of cells of the rectangle. -/
theorem last_block_constraint (N k β : ℕ) (hk : 0 < k)
    (T : Rect (k * β) N)
    (h : ∀ j : Fin k, j.val + 1 < k →
      T.blockContent (2 * j.val * β) (2 * (j.val + 1) * β) = N * β) :
    T.blockContent (2 * (k - 1) * β) (2 * k * β) = N * β := by
  have hp : ∀ j : ℕ, j < k → T.countBefore (2 * j * β) = j * (N * β) := by
    intro j
    induction j with
    | zero => simp [Rect.countBefore]
    | succ j ih =>
      intro hj
      have hb := h ⟨j, by omega⟩ hj
      have he := T.countBefore_add_block
        (lo := 2 * j * β) (hi := 2 * (j + 1) * β) (by gcongr; omega)
      rw [ih (by omega), hb] at he
      simpa [Nat.add_mul] using he
  have htop : T.countBefore (2 * k * β) = (k * β) * N := by
    have he : 2 * k * β = 2 * (k * β) := by ring
    rw [he]
    unfold Rect.countBefore
    have hall (q : Fin (k * β) × Fin N) : (T.entry q.1 q.2).val < 2 * (k * β) :=
      (T.entry q.1 q.2).isLt
    simp [hall]
  have he := T.countBefore_add_block (lo := 2 * (k - 1) * β) (hi := 2 * k * β)
    (by gcongr; omega)
  rw [htop, hp (k - 1) (by omega)] at he
  have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hm : (k * β) * N = (k-1) * (N * β) + N * β := by
    conv_lhs => rw [← hk']
    ring
  omega

end Moments.Tableaux
