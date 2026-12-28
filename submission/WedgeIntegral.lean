import ChartDecay

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ}

theorem coreAE : ∀ᵐ z : Core n, z.1≠0 := by
  have t : ∀ᵐ u : ℝ, u≠0 := by simp [ae_iff]
  exact Measure.quasiMeasurePreserving_fst.ae t

theorem chartAE : ∀ᵐ z : Chart n, z.1.1≠0 :=
  Measure.quasiMeasurePreserving_fst.ae coreAE

def stripe (z : Chart n) : ℝ :=
  (wedge false).indicator (fun t => |t.1.1|⁻¹ * envelope t.1) z

theorem stripeFiber (z : Core n) :
    (fun w => stripe (z,w)) =
      (Set.Icc (-|z.1|) |z.1|).indicator (fun _ => |z.1|⁻¹ * envelope z) := by
  funext w
  simp only [stripe,Set.indicator,wedge,Set.mem_ofPred_eq,Set.mem_Icc,←abs_le,
    Bool.false_eq_true,ite_false]

theorem stripeInt : Integrable (stripe (n:=n)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × Space n)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let : Measure.IsAddHaarMeasure (volume : Measure (Core n)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have h : Measurable (stripe (n:=n)) := by
    apply Measurable.indicator _ (wedgeMeas _)
    unfold envelope;fun_prop
  apply (integrable_prod_iff h.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with z
    rw [stripeFiber]
    exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  apply ((envelopeInt (E:=Core n)).const_mul 2).congr
  filter_upwards [coreAE] with z hz
  have t (w : ℝ) := congrFun (stripeFiber z) w
  simp only [t,norm_indicator_eq_indicator_norm,integral_indicator measurableSet_Icc,
    setIntegral_const,Real.volume_real_Icc,smul_eq_mul,Real.norm_eq_abs]
  rw [max_eq_left (by linarith [abs_nonneg z.1]),abs_of_nonneg (show 0≤ |z.1|⁻¹ * envelope z by unfold envelope;positivity)]
  have v := abs_ne_zero.mpr hz
  field_simp
  ring

theorem stripeValue (b : Bool) {z : Chart n} (h : z∈wedge b) :
    stripe z = |z.1.1|⁻¹ * envelope z.1 := by
  apply Set.indicator_of_mem
  cases b
  · exact h
  exact le_of_lt (show |z.2| < |z.1.1| from h)

theorem stripeNonneg (z : Chart n) : 0≤stripe z := by
  unfold stripe
  apply Set.indicator_nonneg
  intro t _
  unfold envelope;positivity

#print axioms coreAE
#print axioms chartAE
#print axioms stripeFiber
#print axioms stripeInt
#print axioms stripeValue
#print axioms stripeNonneg
end BoxCount
