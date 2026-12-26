import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset
noncomputable section
namespace BoxCount


theorem byParts (n : ℕ) (P w : ℕ → ℝ) :
    (∑ i ∈ range n, w i * (P (i+1)-P i)) =
    w n * P n - w 0 * P 0 + ∑ i ∈ range n, (w i - w (i+1))*P (i+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_range_succ, ih]; ring

theorem boundedVariation (n : ℕ) (P w : ℕ → ℝ) (B : ℝ) (h : P 0 = 0)
    (hp : ∀ j ≤ n, |P j| ≤ B) :
    |∑ i ∈ range n, w i * (P (i+1)-P i)| ≤
    (|w n| + ∑ i ∈ range n, |w i - w (i+1)|)*B := by
  rw [byParts, h, mul_zero, sub_zero, add_mul, sum_mul]
  refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hp n le_rfl) (abs_nonneg _)
  · refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i hi => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hp _ (mem_range.mp hi)) (abs_nonneg _)

/-- Isolate the diagonal mean on the entire line, correcting for the
short segment already used for the volume. -/
theorem assemble {S L W volume diag mean central outer removed tail E F G H : ℝ}
    (hl : 0 < L) (hw : 0 ≤ W)
    (rep : S = W/L*(central + outer - removed + tail) + mean)
    (hv : |central-volume| ≤ E)
    (ho : |outer| ≤ F) (hr : |removed| ≤ G) (ht : |tail| ≤ H)
    {D : ℝ} (hd : |mean-diag| ≤ D) :
    |S-(W/L*volume+diag)| ≤ W/L*(E+F+G+H) + D := by
  have aux : |central-volume + outer + -removed + tail| ≤ E+F+G+H := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ht)
    refine (abs_add_le _ _).trans (add_le_add ?_ (by simpa using hr : |-removed| ≤ G))
    exact (abs_add_le _ _).trans (add_le_add hv ho)
  rw [rep, show W/L*(central+outer-removed+tail)+mean-(W/L*volume+diag) =
    W/L*(central-volume+outer+ -removed+tail)+(mean-diag) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ hd)
  rw [abs_mul,abs_of_nonneg (div_nonneg hw hl.le)]
  exact mul_le_mul_of_nonneg_left aux (div_nonneg hw hl.le)

theorem critical {M : ℝ} (d : ℕ) (hm : 0 < M) :
    M^d/M^(d-2)*M^(d-2) = M^d := by
  exact div_mul_cancel₀ _ (by positivity)

#print axioms byParts
#print axioms boundedVariation
#print axioms assemble
#print axioms critical
end BoxCount
