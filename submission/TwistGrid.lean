import LatticeEnvelope

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {E I : Type} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] [Countable I]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : ℝ}


def zoom (M : ℝ) (f : E → ℂ) := fun x => f (M⁻¹ • x)

omit [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [MeasureSpace E] [BorelSpace E] in
theorem mixedZoom (M : ℝ) (us : List E) (f : E → ℂ) (x : E) :
    mixed us (zoom M f) x = mixed (us.map (M⁻¹ • ·)) f (M⁻¹ • x) := by
  induction us generalizing x with
  | nil => rfl
  | cons u us ih =>
    rw [mixedShift,List.map_cons,mixedShift]
    simp only [shiftDiff,ih,smul_add]

theorem zoomInt (Q : QuadraticPhase E) (s : ℝ) (f : SchwartzMap E ℂ) (h : 1≤M) :
    Integrable (zoom M (twist Q s f)) := by
  have c : Continuous (twist Q s f) := continuous_iff_continuousAt.mpr
    fun x => (twistD Q s f x).continuousAt
  have v : Integrable (twist Q s f) := f.integrable.norm.mono' c.aestronglyMeasurable
    (Eventually.of_forall fun x => (twistNorm Q s f x).le)
  exact v.comp_smul (inv_ne_zero (by linarith : M≠0))

theorem zoomSummable (g : Tiling E I) (Q : QuadraticPhase E) (s : ℝ) (f : SchwartzMap E ℂ)
    (h : 1≤M) (v : E) : Summable (samplesAt g (zoom M (twist Q s f)) v) := by
  obtain ⟨C,_,t⟩ := weightDecay f (decayOrder E)
  apply Summable.of_norm_bounded ((gridEnvelope g h v).1.mul_left C)
  intro i
  unfold samplesAt zoom envelope
  rw [twistNorm,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact t _

theorem discreteBound (g : Tiling E I) (h : 1≤M) (f : E → ℂ) {B : ℝ}
    (w : ∀ x, ‖f x‖*(1+‖M⁻¹ • x‖)^decayOrder E ≤ B) (p : 0≤B) :
    ‖discrete g f‖ ≤ B * (2^decayOrder E * M^Module.finrank ℝ E * ∫ x : E, envelope x) := by
  have v := gridEnvelope g h 0
  simp only [add_zero] at v
  have j (i : I) : ‖f (g.lift i)‖ ≤ B * envelope (M⁻¹ • g.lift i) := by
    rw [envelope,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact w _
  have a := Summable.of_nonneg_of_le (fun i => norm_nonneg _) j (v.1.mul_left B)
  apply (norm_tsum_le_tsum_norm a).trans
  apply (a.tsum_le_tsum j (v.1.mul_left B)).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left v.2 p

#print axioms mixedZoom
#print axioms zoomInt
#print axioms zoomSummable
#print axioms discreteBound
end BoxCount
