import HighDecay

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n d l : ℕ} {x : Ratios (n+1)} {N T : ℝ}

theorem centeredNorm (y : Ratios d) (rev : Bool) (t : ℝ) (z : Site d) :
    ‖restrictRay y rev t z‖≤2 := by
  apply (norm_sub_le _ _).trans
  rw [ray,norm_phase,diagonal]
  split <;> norm_num

theorem testCrude (h : 1≤N) (R : ℕ) (rev : Bool) (v : Site (n+2))
    (x : Ratios (n+1)) (t : ℝ) :
    ‖tested N R rev v x t‖≤((sites (n+2) R).card:ℝ)*2 := by
  rw [testIdentity,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0<N)]
  have u := pow_le_one₀ (by positivity : 0≤N⁻¹) (inv_le_one_of_one_le₀ h) (n:=n+2)
  apply (mul_le_of_le_one_left (norm_nonneg _) u).trans
  unfold arraySum
  apply (norm_sum_le _ _).trans
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro z _
  rw [norm_mul,kernelNorm,one_mul]
  exact centeredNorm _ _ _ _

def modeInt (n l : ℕ) (rev : Bool) (x : Ratios (n+1)) (T : ℝ) (v : Site (n+2)) :=
  ∫ t in startTime l..T, tested (2^l) (testRadius n l) rev v x t

theorem crudeTime {T : ℝ} (a : startTime l≤T) (b : T≤upperTime n l) :
    |T-startTime l| ≤ 3*((2:ℝ)^l)^(n+1) := by
  have t := timeCap n l
  rw [stepSize,rangeBound] at t
  rw [abs_of_nonneg (sub_nonneg.mpr a)]
  unfold upperTime at b
  linarith [(earlyTimes n l).1]

theorem crudeMode (rev : Bool) (x : Ratios (n+1)) (a : startTime l≤T) (b : T≤upperTime n l)
    (v : Site (n+2)) :
    ‖modeInt n l rev x T v‖≤((sites (n+2) (testRadius n l)).card:ℝ)*2*
      (3*((2:ℝ)^l)^(n+1)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (crudeTime a b) (by positivity))
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  exact fun t _ => testCrude (one_le_pow₀ (by norm_num)) _ _ _ _ t

def finiteOsc (n l : ℕ) (a : Site (n+2) → ℂ) (rev : Bool) (x : Ratios (n+1)) (t : ℝ) :=
  (((2:ℝ)^l:ℂ)⁻¹)^(n+2) * arraySum (testRadius n l) a (restrictRay (sector x) rev t)

theorem finiteExpansion (n l : ℕ) (a : Site (n+2) → ℂ) (rev : Bool) (x : Ratios (n+1)) (t : ℝ) :
    finiteOsc n l a rev x t = ∑ v ∈ sites (n+2) (testRadius n l),
      boxCoeff (testRadius n l) a v * tested (2^l) (testRadius n l) rev v x t := by
  rw [finiteOsc,expandArray,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [testIdentity]
  push_cast
  ring

theorem finiteIntegrated (n l : ℕ) (a : Site (n+2) → ℂ) (rev : Bool) (x : Ratios (n+1)) (T : ℝ) :
    (∫ t in startTime l..T, finiteOsc n l a rev x t) =
      ∑ v ∈ sites (n+2) (testRadius n l), boxCoeff (testRadius n l) a v * modeInt n l rev x T v := by
  simp only [finiteExpansion,modeInt]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
  · exact fun v _ => (continuous_const.mul (testedCont _ _ _ v x)).intervalIntegrable _ _

#print axioms centeredNorm
#print axioms testCrude
#print axioms crudeTime
#print axioms crudeMode
#print axioms finiteExpansion
#print axioms finiteIntegrated
end BoxCount
