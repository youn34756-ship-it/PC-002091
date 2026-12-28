import ExceptionalSet

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {N C a h V : ℝ}

def scoreLevel (n : ℕ) (N : ℝ) := N^((n:ℝ)-1/4)/2

theorem earlyPower (hn : 2≤n) (hN : 1≤N) (hc : 0<C)
    (ha : 0<a) (u : 1/a ≤ 2*N^((11:ℝ)/10)) :
    Real.sqrt (C*N^((1:ℝ)/250)*(1/a)^n) / scoreLevel n N ≤
      (2*Real.sqrt (C*2^n))*N^(-(3:ℝ)/5) := by
  have p : 0<N := by linarith
  have w : (2:ℝ)≤n := by exact_mod_cast hn
  have e : (1:ℝ)/250+11/10*n ≤ (-3/5+(n:ℝ)-1/4)*↑(2:ℕ) := by
    push_cast;linarith
  unfold scoreLevel
  rw [div_le_iff₀ (by positivity),Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u n)
    (by positivity : 0≤C*N^((1:ℝ)/250)))
  have r := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN e)
    (show 0≤C*2^n by positivity)
  rw [Real.rpow_add p,Real.rpow_mul_natCast p.le, Real.rpow_mul_natCast p.le,
    show -3/5+(n:ℝ)-1/4= -3/5+(n-1/4) by ring,Real.rpow_add p] at r
  rw [mul_pow (2:ℝ),mul_pow _ (_/2),mul_pow _ (N^(-(3:ℝ)/5)),
    mul_pow _ (Real.sqrt _),Real.sq_sqrt (by positivity)]
  linarith only [r]

theorem latePower (hn : 2≤n) (hN : 1≤N) (hc : 0<C) (hV : 0<V)
    {m : ℕ} (hh : 0≤h) (u : 2^m*h ≤ 2*N^((n:ℝ)+1/10))
    (v : (m:ℝ)+1≤V*N^((1:ℝ)/4)) :
    (m+1:ℝ)^2*(2^m*h)*(C*N^((1:ℝ)/250)) / (scoreLevel n N)^2 ≤
      (8*V^2*C)*N^(-(3:ℝ)/5) := by
  have p : 0<N := by linarith
  have w : (2:ℝ)≤n := by exact_mod_cast hn
  have e : ((1:ℝ)/4)*↑(2:ℕ)+((n:ℝ)+1/10)+1/250 ≤ -3/5+((n:ℝ)-1/4)*↑(2:ℕ) := by
    push_cast;linarith
  unfold scoreLevel
  rw [div_le_iff₀ (by positivity)]
  apply le_trans (b:=(V*N^((1:ℝ)/4))^2*(2*N^((n:ℝ)+1/10))*(C*N^((1:ℝ)/250)))
  · gcongr
  have r := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN e)
    (show 0≤2*V^2*C by positivity)
  rw [Real.rpow_add p,Real.rpow_add p,Real.rpow_add p (-3/5),Real.rpow_mul_natCast p.le,
    Real.rpow_mul_natCast p.le] at r
  rw [mul_pow]
  linarith only [r]

#print axioms earlyPower
#print axioms latePower
end BoxCount
