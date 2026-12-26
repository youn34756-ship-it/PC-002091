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


variable {ι κ : Type*}

/-- Weighted Schur test for the two-time covariance kernel. The weights
can contain the mesh size. The two factors encode the square roots
of the respective absolute frequencies. -/
theorem schur (I : Finset ι) (J : Finset κ) (K : ι → κ → ℝ)
    (f : ι → ℝ) (g : κ → ℝ) (a b C : ℝ)
    (hn : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ K i j)
    (hr : ∀ i ∈ I, b^2 * ∑ j ∈ J, K i j ≤ C)
    (hc : ∀ j ∈ J, a^2 * ∑ i ∈ I, K i j ≤ C) :
    2*a*b * (∑ i ∈ I, ∑ j ∈ J, K i j * f i * g j) ≤
      C * (∑ i ∈ I, (f i)^2) + C * ∑ j ∈ J, (g j)^2 := by
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ J, (b^2 * K i j * (f i)^2 + a^2 * K i j * (g j)^2) := by
      simp only [mul_sum]
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      nlinarith only [mul_nonneg (hn i hi j hj) (sq_nonneg (b*f i - a*g j))]
    _ ≤ _ := by
      simp only [sum_add_distrib]
      apply add_le_add
      · rw [mul_sum]
        exact sum_le_sum fun i hi => by
          simpa only [mul_sum, sum_mul] using mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg (f i))
      · rw [sum_comm, mul_sum]
        exact sum_le_sum fun j hj => by
          simpa only [mul_sum, sum_mul] using mul_le_mul_of_nonneg_right (hc j hj) (sq_nonneg (g j))

theorem weightedCauchy (I : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ I, f i * g i)^2 ≤ (∑ i ∈ I, f i ^ 2) * ∑ i ∈ I, g i ^ 2 := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, (f i * g i) * (f j * g j) := by
      rw [sq, sum_mul]; simp only [mul_sum]
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, ((f i ^ 2 * g j ^ 2 + f j ^ 2 * g i ^ 2) / 2) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      nlinarith [sq_nonneg (f i * g j - f j * g i)]
    _ = _ := by
      simp only [div_eq_mul_inv, sum_add_distrib, ← mul_sum, ← sum_mul]
      ring

theorem covarianceSum (I : Finset ι) (u w : ι → ℝ) (V : ι → ι → ℝ) (C : ℝ)
    (hp : 0 ≤ C)
    (h : ∀ i ∈ I, ∀ j ∈ I, V i j ≤ C * (u i * w i) * (u j * w j)) :
    (∑ i ∈ I, ∑ j ∈ I, V i j) ≤ C * ((∑ i ∈ I, u i ^ 2) * ∑ i ∈ I, w i ^ 2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weightedCauchy I u w) hp)
  rw [sq, ← mul_assoc, mul_sum I _ C, sum_mul]
  simp only [mul_sum]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj => h i hi j hj

#print axioms schur
#print axioms weightedCauchy
#print axioms covarianceSum
end BoxCount
