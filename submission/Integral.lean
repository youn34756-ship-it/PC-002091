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
import Mathlib.MeasureTheory.Integral.Prod
open Finset
noncomputable section
namespace BoxCount


open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Integral form of the two-frequency estimate. Here B is the squared
L² norm on the interval and the column bound is used via Fubini. -/
theorem kernelIntegral [SFinite μ] (K : X → X → ℝ) (f : X → ℝ) (a b C : ℝ)
    (h : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, b^2 * (∫ y, K x y ∂μ) ≤ C)
    (hc : ∀ y, a^2 * (∫ x, K x y ∂μ) ≤ C)
    (hf : Integrable (fun x => (f x)^2) μ)
    (iu : Integrable (Function.uncurry (fun x y => K x y * f x * f y)) (μ.prod μ))
    (iv : Integrable (Function.uncurry (fun x y => b^2 * K x y * (f x)^2)) (μ.prod μ))
    (iw : Integrable (Function.uncurry (fun x y => a^2 * K x y * (f y)^2)) (μ.prod μ)) :
    2*a*b * (∫ x, ∫ y, K x y * f x * f y ∂μ ∂μ) ≤
      2*C * ∫ x, (f x)^2 ∂μ := by
  have z := integral_mono (iu.const_mul (2*a*b)) (iv.add iw)
    (show ∀ p : X × X, 2*a*b * (K p.1 p.2 * f p.1 * f p.2) ≤
        b^2 * K p.1 p.2 * (f p.1)^2 + a^2 * K p.1 p.2 * (f p.2)^2 from by
      intro p
      nlinarith only [mul_nonneg (h p.1 p.2) (sq_nonneg (b*f p.1-a*f p.2))])
  simp only [Pi.add_apply] at z
  rw [integral_const_mul, integral_add iv iw, integral_prod _ iu,
    integral_prod _ iv, integral_prod_symm _ iw] at z
  refine z.trans ?_
  rw [show 2*C = C+C by ring, add_mul]
  apply add_le_add
  · rw [← integral_const_mul]
    apply integral_mono iv.integral_prod_left (hf.const_mul C)
    intro x
    simp only [Function.uncurry, integral_mul_const, integral_const_mul]
    exact mul_le_mul_of_nonneg_right (hr x) (sq_nonneg _)
  · rw [← integral_const_mul]
    apply integral_mono iw.integral_prod_right (hf.const_mul C)
    intro y
    simp only [Function.uncurry, integral_mul_const, integral_const_mul]
    exact mul_le_mul_of_nonneg_right (hc y) (sq_nonneg _)

#print axioms kernelIntegral
end BoxCount
