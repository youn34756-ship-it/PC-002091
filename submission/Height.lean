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


/-- Squared row length after normalizing the flow parameter. -/
theorem rowIdentity (a M ξ p q : ℝ) (ha : 0 < a) :
    (q*a/M)^2 + ((q*a*ξ-p/a)*M)^2 =
    (a*(q/M))^2 + ((M/a)*(q*(a^2*ξ)-p))^2 := by
  congr 1
  · ring
  · congr 1
    field_simp

theorem compareRows (a b u v c : ℝ) (ha : c^2 ≤ a^2) (hb : c^2 ≤ b^2) :
    c^2*(u^2+v^2) ≤ (a*u)^2+(b*v)^2 := by
  nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg u),
    mul_le_mul_of_nonneg_right hb (sq_nonneg v)]

theorem denominatorBound {q N Y z : ℝ} (hn : 0 < N) (hy : 0 < Y)
    (h : (q/N)^2+(N*z)^2 ≤ (1/Y)^2) :
    q ≤ N/Y ∧ |z| ≤ 1/(N*Y) := by
  have hh : q/N ≤ 1/Y := by
    nlinarith [sq_nonneg (N*z), show 0 < 1/Y by positivity]
  have hz : N*|z| ≤ 1/Y := by
    nlinarith [sq_abs z, show 0 < 1/Y by positivity,
      show (N*|z|)^2 = (N*z)^2 by rw [mul_pow,sq_abs,mul_pow],sq_nonneg (q/N)]
  constructor
  · rw [div_le_iff₀ hn] at hh
    exact hh.trans_eq (by ring)
  · rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hy] at hz
    linarith

theorem tailCost {Q N Y : ℝ} (hn : 0 < N) (hy : 0 < Y)
    (hq : Q ≤ N/Y) : Q * (2/(N*Y)) ≤ 2/Y^2 := by
  refine le_trans (mul_le_mul_of_nonneg_right hq (by positivity)) ?_
  exact le_of_eq (by field_simp)

theorem shortLayer {d : ℕ} {T V y z : ℝ} (ht : 0 < T)
    (hs : T*y^2 ≤ V) (hz : z^2 ≤ T*V) :
    T^d * (y^d*z)^2 ≤ V^d * (T*V) := by
  rw [mul_pow, ← mul_assoc, pow_right_comm y d 2, ← mul_pow]
  have hy := mul_nonneg ht.le (sq_nonneg y)
  exact mul_le_mul (pow_le_pow_left₀ hy hs d) hz (sq_nonneg z)
    (pow_nonneg (hy.trans hs) d)

#print axioms rowIdentity
#print axioms compareRows
#print axioms denominatorBound
#print axioms tailCost
#print axioms shortLayer
end BoxCount
