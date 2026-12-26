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

theorem factorPair (u v : ℤ) : u^2-v^2 = (u-v)*(u+v) := by ring

theorem zeroFrequency {u v : ℤ} : u^2-v^2 = 0 ↔ u=v ∨ u = -v := by
  rw [factorPair, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

theorem divisorUnique {u v s t : ℤ} (h : u^2-v^2 = s^2-t^2)
    (hu : u^2-v^2 ≠ 0) (he : u-v = s-t) : u=s ∧ v=t := by
  rw [factorPair, factorPair, he] at h
  have hn : s-t ≠ 0 := by
    rw [factorPair, he] at hu
    intro hz
    simp [hz] at hu
  have := mul_left_cancel₀ hn h
  constructor <;> linarith

theorem sumEnergy (I : Finset ι) (r : ι → ℝ) (H : ℝ)
    (h : ∀ i ∈ I, 0 ≤ r i ∧ r i ≤ H) :
    (∑ i ∈ I, (r i)^2) ≤ H * (∑ i ∈ I, r i) := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h i hi).2 (h i hi).1

/-- Summing before or after grouping by frequency. -/
theorem groupModes [DecidableEq κ] (I : Finset ι) (J : Finset κ)
    (ν : ι → κ) (a : ι → ℝ) (h : ∀ i ∈ I, ν i ∈ J) :
    (∑ n ∈ J, ∑ i ∈ I, if ν i = n then a i else 0) = ∑ i ∈ I, a i := by
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by simp [h i hi]

theorem overlapLoss (d : ℕ) (F : Finset ι) (count : ι → ℕ)
    (h : ∀ i ∈ F, count i ≤ 2^d) (v : ι → ℝ)
    (hv : ∀ i ∈ F, 0 ≤ v i) :
    (∑ i ∈ F, (count i : ℝ) * v i) ≤ (2:ℝ)^d * (∑ i ∈ F, v i) := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (by exact_mod_cast h i hi) (hv i hi)

#print axioms factorPair
#print axioms zeroFrequency
#print axioms divisorUnique
#print axioms sumEnergy
#print axioms groupModes
#print axioms overlapLoss
end BoxCount
