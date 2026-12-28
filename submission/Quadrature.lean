import TwistGrid

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {E I : Type} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] [Countable I]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : ℝ}


theorem quadrature (g : Tiling E I) (Q : QuadraticPhase E) (f : SchwartzMap E ℂ) (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℝ, 1≤M → ∀ s : ℝ,
      ‖discrete g (zoom M (twist Q s f)) -
        (M:ℂ)^Module.finrank ℝ E * (∫ x, twist Q s f x)‖ ≤
          C*M^Module.finrank ℝ E*((1+‖rate s‖)*M⁻¹)^(k+1) := by
  obtain ⟨A,a,t⟩ := twistEstimate Q (k+1) (decayOrder E) f
  let Z := ∫ x : E, envelope x
  have z : 0≤Z := integral_nonneg fun x => by unfold envelope;positivity
  refine ⟨1+A*2^decayOrder E*Z,by positivity,?_⟩
  intro M h s
  have p : 0<M := by linarith
  have w : (∫ x, zoom M (twist Q s f) x) =
      (M:ℂ)^Module.finrank ℝ E * (∫ x, twist Q s f x) := by
    unfold zoom
    rw [Measure.integral_comp_inv_smul,abs_of_pos (by positivity),Complex.real_smul,
      Complex.ofReal_pow]
  rw [←w]
  apply discreteError g (zoomInt Q s f h) (zoomSummable g Q s f h) k
  intro us e r
  let B := ((1+‖rate s‖)*M⁻¹)^(k+1)
  apply (discreteBound g h _ (B:=A*B) ?_ (by unfold B;positivity)).trans
  · change A*B * (2^decayOrder E * M^Module.finrank ℝ E * Z) ≤
        (1 + A*2^decayOrder E*Z)*M^Module.finrank ℝ E*B
    have u : 0≤B := by unfold B;positivity
    linarith only [mul_nonneg (pow_nonneg p.le (Module.finrank ℝ E)) u]
  intro x
  rw [mixedZoom]
  apply t s _ (by positivity) (inv_le_one_of_one_le₀ h) _ (by simpa using e)
  intro y hy
  obtain ⟨u,v,rfl⟩ := List.mem_map.mp hy
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (r u v)

#print axioms quadrature
end BoxCount
