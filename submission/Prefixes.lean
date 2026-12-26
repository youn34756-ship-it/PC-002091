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

open Finset
noncomputable section
namespace BoxCount


/-- At a fixed point in parameter space, total integral and sum
of squares over every node of a binary interval tree. -/
inductive Tree : ℕ → ℝ → ℝ → Type where
| leaf (v : ℝ) : Tree 0 v (v^2)
| fork {n : ℕ} {v w a b : ℝ} (l : Tree n v a) (r : Tree n w b) :
    Tree (n+1) (v+w) ((v+w)^2+a+b)

inductive Prefix : {n : ℕ} → {v a : ℝ} → Tree n v a → ℝ → Prop where
| nil (v : ℝ) : Prefix (.leaf v) 0
| allLeaf (v : ℝ) : Prefix (.leaf v) v
| left {n : ℕ} {v w a b x : ℝ} {l : Tree n v a} {r : Tree n w b} :
    Prefix l x → Prefix (.fork l r) x
| right {n : ℕ} {v w a b x : ℝ} {l : Tree n v a} {r : Tree n w b} :
    Prefix r x → Prefix (.fork l r) (v+x)

theorem totalBound {n : ℕ} {v a : ℝ} (t : Tree n v a) : v^2 ≤ a := by
  induction t with
  | leaf => exact le_rfl
  | @fork n v w a b l r ih jh => nlinarith [sq_nonneg v, sq_nonneg w]

theorem prefixBound {n : ℕ} {v a x : ℝ} {t : Tree n v a} (p : Prefix t x) :
    x^2 ≤ ((n : ℝ)+1)*a := by
  induction p with
  | nil => simp [sq_nonneg]
  | allLeaf => simp
  | @left n v w a b x l r _ ih =>
    push_cast
    have ha := (sq_nonneg _).trans (totalBound l)
    have hb := (sq_nonneg _).trans (totalBound r)
    refine le_trans ih (mul_le_mul (by linarith) (by nlinarith [sq_nonneg (v+w)]) ha (by positivity))
  | @right n v w a b x l r _ ih =>
    push_cast
    have h : 0 < (n : ℝ)+1 := by positivity
    have hv := totalBound l
    have aux : (v+x)^2 ≤ ((n : ℝ)+1+1)*(v^2+b) := by
      apply le_of_mul_le_mul_left _ h
      nlinarith only [sq_nonneg (((n : ℝ)+1)*v-x),
        mul_le_mul_of_nonneg_left ih (show 0 ≤ (n : ℝ)+1+1 by positivity)]
    refine le_trans aux (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith [sq_nonneg (v+w)]

theorem joinVariance {E L R V A B n : ℝ} (he : E ≤ V*(A+B))
    (hl : L ≤ n*V*A) (hr : R ≤ n*V*B) :
    E+L+R ≤ (n+1)*V*(A+B) := by linarith

theorem maximalVariance {E V P T n : ℝ} (hn : 0 ≤ n)
    (hE : E ≤ n*V*T) (hP : P ≤ n*E) : P ≤ n^2*V*T := by
  nlinarith only [hP, mul_le_mul_of_nonneg_left hE hn]

#print axioms totalBound
#print axioms prefixBound
#print axioms joinVariance
#print axioms maximalVariance
end BoxCount
