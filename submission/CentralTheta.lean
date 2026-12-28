import CentralRate

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n d l : ℕ} {x : Ratios (n+1)} {M N T : ℝ}


theorem centralTheta (y : Ratios d) (f : Weight d) (J : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℝ, 1≤M → ∀ t : ℝ, |t|≤lowerCut M →
      ‖theta y f M false t - (M:ℂ)^d * oscillatory y f (M^2*t)‖ * M^J ≤ C := by
  let a := d+d+J+1
  obtain ⟨C,c,v⟩ := quadrature (piTiles pairTiles d) (boxQ y) f (20*a-1)
  have w : 0<rateCap := by unfold rateCap;positivity
  refine ⟨C*rateCap^(20*a),by positivity,?_⟩
  intro M h t q
  have p : 0<M := by linarith
  have e := v M h (M^2*t)
  rw [show 20*a-1+1=20*a by unfold a;omega,spaceDimension,discreteTwist y f p] at e
  have m : (M:ℂ)≠0 := by exact_mod_cast p.ne'
  have j : (M:ℂ)^d * oscillatory y f (M^2*t) =
      ((M:ℂ)⁻¹)^d * ((M:ℂ)^(d+d) * ∫ x, twist (boxQ y) (M^2*t) f x) := by
    rw [pow_add,←mul_assoc,←mul_assoc,←mul_pow,
      inv_mul_cancel₀ m,one_pow,one_mul]
    rfl
  rw [j,theta,←mul_sub,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos p]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h)))
    (by positivity)).trans
  apply (mul_le_mul_of_nonneg_right e (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (rateSaving h q a) c.le)
  rw [show a=d+d+J+1 from rfl]
  let D := ((1+‖rate (M^2*t)‖)*M⁻¹)^(20*(d+d+J+1))
  have u := le_mul_of_one_le_right (by positivity : 0≤C*M^(d+d+J)*D) h
  rw [pow_succ M (d+d+J),pow_add M (d+d) J]
  unfold D at u
  rw [pow_add M (d+d) J] at u
  linarith only [u]

#print axioms centralTheta
end BoxCount
