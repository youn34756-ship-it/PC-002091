import BoxQuadratic

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n d l : ℕ} {x : Ratios (n+1)} {M N T : ℝ}


def rateCap := 1 + ‖(2:ℂ)*Real.pi*Complex.I‖

theorem centralRate (h : 1≤M) {t : ℝ} (q : |t|≤lowerCut M) :
    (1+‖rate (M^2*t)‖)*M⁻¹*M^((1:ℝ)/20) ≤ rateCap := by
  have p : 0<M := by linarith
  have v : M^((1:ℝ)/20)≤M := by
    simpa using Real.rpow_le_rpow_of_exponent_le h (show (1:ℝ)/20≤1 by norm_num)
  have a : M * lowerCut M * M^((1:ℝ)/20) = 1 := by
    unfold lowerCut
    rw [mul_assoc,←Real.rpow_add p,show -(21:ℝ)/20+1/20= -1 by norm_num,
      Real.rpow_neg_one,mul_inv_cancel₀ p.ne']
  have j := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q p.le)
    (by positivity : 0≤M^((1:ℝ)/20))
  rw [a] at j
  rw [rate,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0<M^2)]
  unfold rateCap
  have b := mul_le_mul_of_nonneg_left j (norm_nonneg ((2:ℂ)*Real.pi*Complex.I))
  field_simp
  linarith only [v,mul_le_mul_of_nonneg_left b p.le]

theorem rateSaving (h : 1≤M) {t : ℝ} (q : |t|≤lowerCut M) (a : ℕ) :
    M^a * ((1+‖rate (M^2*t)‖)*M⁻¹)^(20*a) ≤ rateCap^(20*a) := by
  have p : 0<M := by linarith
  have u := pow_le_pow_left₀ (by positivity) (centralRate h q) (20*a)
  rw [mul_pow _ (M^((1:ℝ)/20)),pow_mul (M^((1:ℝ)/20)),
    ←Real.rpow_mul_natCast p.le,show (1:ℝ)/20*↑(20:ℕ)=1 by norm_num,
    Real.rpow_one,mul_comm] at u
  exact u

#print axioms centralRate
#print axioms rateSaving
end BoxCount
