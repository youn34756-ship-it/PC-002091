import ShiftIntegral

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

open scoped ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] [NormedSpace ℝ E] [FiniteDimensional ℝ E]


def correlation (F : E → ℂ) (v : E) := ∫ x, conj (F x) * F (x+v)

theorem correlationIdentity (F : E → ℂ) (h : Integrable F) :
    Integrable (correlation F) ∧
      (∫ v, correlation F v) = (↑(‖∫ x, F x‖^2):ℂ) := by
  have j : Integrable (fun x => conj (F x)) := by
    apply h.norm.mono' h.aestronglyMeasurable.star
    filter_upwards with x
    exact (RCLike.norm_conj _).le
  have i : Integrable (Function.uncurry (fun v x => conj (F x) * F (x+v)))
      (volume.prod volume) :=
    (measurePreserving_prod_add_swap _ _).integrable_comp_of_integrable (j.mul_prod h)
  refine ⟨i.integral_prod_left,?_⟩
  unfold correlation
  rw [integral_integral_swap i]
  simp_rw [integral_const_mul,integral_add_left_eq_self]
  rw [integral_mul_const,integral_conj,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

def beat (Q : QuadraticPhase E) (s : ℝ) (v x : E) :=
  phase (s*(Q.value (x+v) - Q.value x))

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E] in
theorem beatContinuous (Q : QuadraticPhase E) (s : ℝ) (v : E) :
    Continuous (beat Q s v) := by
  have c : Continuous Q.value :=
    continuous_iff_continuousAt.mpr fun x => (Q.correct x).continuousAt
  exact Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.mul
      ((c.comp (continuous_id.add continuous_const)).sub c))))

omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [FiniteDimensional ℝ E] in
theorem beatIdentity (Q : QuadraticPhase E) (s : ℝ) (f : SchwartzMap E ℂ) (v : E) :
    correlation (twist Q s f) v = ∫ x, cross f v x*beat Q s v x := by
  apply integral_congr_ae
  filter_upwards with x
  simp only [twist,smul_eq_mul,map_mul,cross,beat,phase,←Complex.exp_conj,
    Complex.conj_ofReal,Complex.conj_I]
  rw [show (2:ℂ)*Real.pi*Complex.I*↑(s*(Q.value (x+v)-Q.value x)) =
      conj (2*Real.pi*Complex.I*↑(s*Q.value x)) + 2*Real.pi*Complex.I*↑(s*Q.value (x+v)) by
        simp [map_ofNat];ring,Complex.exp_add]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

#print axioms correlationIdentity
#print axioms beatContinuous
#print axioms beatIdentity
end BoxCount
