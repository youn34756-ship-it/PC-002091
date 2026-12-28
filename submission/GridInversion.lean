import BoxTransform

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d R : ℕ}

def boxCoeff (R : ℕ) (a : Site d → ℂ) (v : Site d) :=
  ((sites d R).card:ℂ)⁻¹ * ∑ y ∈ sites d R, a y * kernel R v (-y)

theorem sitesPositive (d R : ℕ) : 0<(sites d R).card := by
  rw [siteSize,width];positivity

theorem gridInversion (a : Site d → ℂ) {z : Site d} (h : z∈sites d R) :
    ∑ v ∈ sites d R, boxCoeff R a v * kernel R v z = a z := by
  have c : ((sites d R).card:ℂ)≠0 := by exact_mod_cast (sitesPositive d R).ne'
  simp only [boxCoeff,mul_assoc,←mul_sum]
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  have e (y : Site d) (hy : y∈sites d R) :
      ∑ v ∈ sites d R, a y * (kernel R v (-y) * kernel R v z) =
        if z=y then a y*((sites d R).card:ℂ) else 0 := by
    simp only [←mul_sum,←kernelAdd,neg_add_eq_sub,siteOrtho h hy,mul_ite,mul_zero]
  rw [sum_congr rfl e,sum_ite_eq,ite_eq_left h,mul_comm (a z),inv_mul_cancel_left₀ c]

theorem boxCoeffBound {a : Site d → ℂ} {C : ℝ}
    (p : ∀ z ∈ sites d R, ‖a z‖≤C) (v : Site d) : ‖boxCoeff R a v‖≤C := by
  have h : 0<((sites d R).card:ℝ) := by exact_mod_cast sitesPositive d R
  rw [boxCoeff,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ h]
  apply (norm_sum_le _ _).trans
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro z hz
  rw [norm_mul,kernelNorm,mul_one]
  exact p _ hz

def arraySum (R : ℕ) (a f : Site d → ℂ) := ∑ z ∈ sites d R, a z * f z

theorem expandArray (R : ℕ) (a f : Site d → ℂ) :
    arraySum R a f =
    ∑ v ∈ sites d R, boxCoeff R a v * arraySum R (kernel R v) f := by
  simp only [arraySum,mul_sum,←mul_assoc]
  rw [sum_comm (s:=sites d R) (t:=sites d R)]
  apply sum_congr rfl
  intro z hz
  rw [←sum_mul,gridInversion a hz]

#print axioms sitesPositive
#print axioms gridInversion
#print axioms boxCoeffBound
#print axioms expandArray
end BoxCount
