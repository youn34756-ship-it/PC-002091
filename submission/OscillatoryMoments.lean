import MomentDecay

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d : ℕ} {y : Ratios d}

theorem oscillatoryMoments (h : 3≤d) (p : ∀ i, 0<y i) (f : Weight d) :
    Integrable (oscillatory y f) ∧ Integrable (fun s => |s| *‖oscillatory y f s‖) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨A,a,t⟩ := oscillatoryDecay p f
  have b (s : ℝ) (v : 1≤|s|) : ‖oscillatory y f s‖*|s|^3 ≤ Real.sqrt A := by
    rw [Real.le_sqrt (by positivity) a.le,mul_pow,←pow_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ v (show 3*2≤d+d by omega))
      (sq_nonneg _)).trans (t s (by intro e;norm_num [e] at v))
  constructor
  · apply secondPowerInt (oscillatoryCont _ _) (A:=Real.sqrt A)
    intro s v
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ v (by decide : 2≤3))
      (norm_nonneg _)).trans (b s v)
  have j : Integrable (fun s : ℝ => (s:ℂ)*oscillatory y f s) := by
    apply secondPowerInt (Complex.continuous_ofReal.mul (oscillatoryCont _ _)) (A:=Real.sqrt A)
    intro s v
    rw [Pi.mul_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact le_trans (le_of_eq (by ring)) (b s v)
  simpa using j.norm

def oscillatoryMass (y : Ratios d) (f : Weight d) := ∫ s, oscillatory y f s

#print axioms oscillatoryMoments
end BoxCount
