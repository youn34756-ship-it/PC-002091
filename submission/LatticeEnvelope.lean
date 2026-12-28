import TwistEstimate

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {E I : Type} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] [Countable I]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : ℝ}


def decayOrder (E : Type) [NormedAddCommGroup E] [MeasureSpace E] := (volume : Measure E).integrablePower

def envelope (x : E) := ((1+‖x‖)^decayOrder E)⁻¹

theorem envelopeInt : Integrable (envelope (E:=E)) := by
  have e := Measure.integrable_pow_neg_integrablePower (volume : Measure E)
  apply e.congr
  filter_upwards with x
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast]
  rfl

omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem envelopeCompare (x u : E) (p : ‖u‖≤1) :
    envelope x ≤ 2^decayOrder E * envelope (x+u) := by
  have e : 1+‖x+u‖ ≤ 2*(1+‖x‖) := by linarith [norm_add_le x u,norm_nonneg x]
  unfold envelope
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_eq_div,div_le_iff₀ (by positivity),
    ←mul_pow]
  exact pow_le_pow_left₀ (by positivity) e _

theorem gridEnvelope (g : Tiling E I) (h : 1≤M) (v : E) :
    Summable (fun i => envelope (M⁻¹ • (g.lift i + v))) ∧
      (∑' i, envelope (M⁻¹ • (g.lift i+v))) ≤
        2^decayOrder E * M^Module.finrank ℝ E * (∫ x : E, envelope x) := by
  have p : 0<M := by linarith
  let F := fun x : E => envelope (M⁻¹ • (x+v))
  have d : Integrable F := (envelopeInt.comp_smul (inv_ne_zero p.ne')).comp_add_right v
  have t := tilingIntegral g d
  let C := (2:ℝ)^decayOrder E
  have a (i : I) : F (g.lift i) ≤ C * ∫ u in g.cell, F (g.lift i + u) := by
    rw [←integral_const_mul]
    have j := integrableOn_const (C:=F (g.lift i)) (μ:=volume)
      (show volume g.cell ≠ ⊤ by rw [g.unitVol];simp)
    have w := setIntegral_mono_on j ((d.comp_add_left (g.lift i)).const_mul C).integrableOn
      g.measurable
    rw [setIntegral_const,Measure.real,g.unitVol,ENNReal.toReal_one,one_smul] at w
    apply w
    intro u hu
    unfold F
    rw [add_right_comm (g.lift i) u v,smul_add _ _ u]
    apply envelopeCompare
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h)).trans (g.small u hu)
  have b := t.mul_left C
  have e : Summable (fun i => F (g.lift i)) := Summable.of_nonneg_of_le
    (fun i => by unfold F envelope;positivity) a b.summable
  refine ⟨e,(e.tsum_le_tsum a b.summable).trans ?_⟩
  rw [b.tsum_eq,show (∫ x, F x) = ∫ x : E, envelope (M⁻¹ • x) from
    integral_add_right_eq_self (fun x : E => envelope (M⁻¹ • x)) v,
    Measure.integral_comp_inv_smul,abs_of_pos (by positivity),smul_eq_mul,←mul_assoc]

#print axioms envelopeInt
#print axioms envelopeCompare
#print axioms gridEnvelope
end BoxCount
