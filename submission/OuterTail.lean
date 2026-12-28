import CenteredCount

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n d l : ℕ} {x : Ratios (n+1)} {M N T L : ℝ}

open scoped FourierTransform


theorem tailPower (n k : ℕ) (p : 0<M) (q : 0<L) (r : L≤M^n)
    {t : ℝ} (h : longLimit n M ≤ |t|) :
    M^k * L ≤ ‖t/L‖^(20*(k+n)) := by
  have e : M^((1:ℝ)/20) ≤ ‖t/L‖ := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos q,le_div_iff₀ q]
    apply (mul_le_mul_of_nonneg_left r (by positivity)).trans
    rw [mul_comm,←Real.rpow_natCast,←Real.rpow_add p]
    exact h
  have a := pow_le_pow_left₀ (by positivity) e 20
  rw [←Real.rpow_mul_natCast p.le,show (1:ℝ)/20*(↑(20:ℕ))=1 by norm_num,Real.rpow_one] at a
  rw [pow_mul]
  apply (mul_le_mul_of_nonneg_left r (by positivity : 0≤M^k)).trans
  rw [←pow_add]
  exact pow_le_pow_left₀ p.le a _

theorem outerTail (n : ℕ) (y : Ratios d) (f : Weight d) (ψ : Profile) :
    ∃ B : ℝ, 0<B ∧ ∀ M : ℝ, 1≤M → ∀ L : ℝ, 0<L → L≤M^n →
      ∀ T : ℝ, longLimit n M≤T →
      ‖∫ t in (Set.Ioc (-T) T)ᶜ, integrand y f ψ M L t‖ ≤ B := by
  let k := 20*(4*d+n)
  let g := fun t : ℝ => ‖t‖^k * ‖ψ t‖
  have a : Integrable g := ψ.integrable_pow_mul volume k
  have b (t : ℝ) : 0≤g t := by unfold g;positivity
  have z : 0≤∫ t, g t := integral_nonneg b
  obtain ⟨C,c,w⟩ := thetaBound f
  refine ⟨1+C*(∫ t, g t),by positivity,?_⟩
  intro M p L q r T u
  let H := fun t => C/L * g (t/L)
  have i : Integrable H := by
    unfold H
    simp_rw [div_eq_mul_inv]
    exact (a.comp_mul_right' (inv_ne_zero q.ne')).const_mul _
  have v : 0≤ᵐ[volume] H := Eventually.of_forall fun t => mul_nonneg (by positivity) (b _)
  apply (norm_integral_le_integral_norm _).trans
  apply (setIntegral_mono_on (integrandInt y f ψ p q).norm.integrableOn i.integrableOn
    measurableSet_Ioc.compl ?_).trans
  · apply (setIntegral_le_integral i v).trans
    unfold H
    rw [integral_const_mul,Measure.integral_comp_div,abs_of_pos q,smul_eq_mul,
      ←mul_assoc,div_mul_cancel₀ _ q.ne']
    linarith
  · intro t ht
    have j : T≤|t| := by
      by_contra! e
      exact ht ⟨(abs_lt.mp e).1,(abs_lt.mp e).2.le⟩
    have m := tailPower n (4*d) (by linarith) q r (u.trans j)
    rw [integrand,norm_mul]
    apply (mul_le_mul_of_nonneg_left (w M p y false t).2 (norm_nonneg _)).trans
    have l := mul_le_mul_of_nonneg_left m
      (by positivity : 0≤C/L * ‖ψ (t/L)‖)
    change _ ≤ C/L * (‖t/L‖^k * ‖ψ (t/L)‖)
    unfold k
    field_simp at l ⊢
    exact l

#print axioms tailPower
#print axioms outerTail
end BoxCount
