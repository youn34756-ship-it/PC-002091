import ModesCount
import HarmonicImports

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def wave (n : ℤ) (x : ℝ) : ℂ := fourier n (x : AddCircle (1:ℝ))

def coefficient (f : ℝ → ℂ) (n : ℤ) := fourierCoeffOn (show (0:ℝ)<1 by norm_num) f n

theorem wave_cont (n : ℤ) : Continuous (wave n) := by
  unfold wave;fun_prop

theorem norm_wave (n : ℤ) (x : ℝ) : ‖wave n x‖=1 := by
  rw [wave,fourier_apply,Circle.norm_coe]

theorem period_wave (n : ℤ) (x : ℝ) : wave n (x+1)=wave n x := by
  simp [wave]

theorem coefficient_formula (f : ℝ → ℂ) (n : ℤ) :
    coefficient f n = ∫ x in (0:ℝ)..1, wave (-n) x*f x := by
  rw [coefficient,fourierCoeffOn_eq_integral]
  simp only [wave,fourier_coe_apply,sub_zero,div_one,one_smul,smul_eq_mul]

theorem wave_integral (m n : ℤ) :
    (∫ x in (0:ℝ)..1, wave (-n) x*wave m x) = if m=n then 1 else 0 := by
  have : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
  have h := fourierCoeff_eq_intervalIntegral (T:=1) (fourier m) n 0
  rw [fourierCoeff_fourier] at h
  simp only [wave,zero_add,div_one,one_smul,smul_eq_mul] at *
  rw [←h]
  by_cases e : m=n
  · subst m;simp
  · simp [e,Ne.symm e]

def poly (I : Finset ModePair) (a : ModePair → ℂ) (x : ℝ) :=
  ∑ z ∈ I, a z*wave (frequency z) x

theorem poly_cont (I : Finset ModePair) (a : ModePair → ℂ) : Continuous (poly I a) :=
  continuous_finsetSum _ (fun _ _ => continuous_const.mul (wave_cont _))

theorem poly_coeff (I : Finset ModePair) (a : ModePair → ℂ) (n : ℤ) :
    coefficient (poly I a) n = ∑ z ∈ I with frequency z=n, a z := by
  rw [coefficient_formula]
  simp only [poly,mul_sum]
  rw [intervalIntegral.integral_finsetSum,sum_filter]
  · apply sum_congr rfl
    intro z _
    simp_rw [mul_left_comm (wave (-n) _) (a z)]
    rw [intervalIntegral.integral_const_mul,wave_integral]
    split <;> simp
  · intro z _
    exact ((wave_cont _).mul (continuous_const.mul (wave_cont _))).intervalIntegrable _ _

#print axioms wave_cont
#print axioms norm_wave
#print axioms period_wave
#print axioms coefficient_formula
#print axioms wave_integral
#print axioms poly_cont
#print axioms poly_coeff
end BoxCount
