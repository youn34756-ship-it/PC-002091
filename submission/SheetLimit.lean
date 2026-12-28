import WedgeIntegral

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

open scoped Topology

variable {n : ℕ} {y : Ratios (n+2)}

def surfaceQuotient (y : Ratios (n+2)) (f : Weight (n+2)) (b : Bool) (z : Chart n) :=
  (↑|lineSlope y b z| : ℂ)⁻¹ * f (sheet y b z)

theorem sliceFiber (p : ∀ i, 0<y i) (b : Bool) (f : Weight (n+2)) (ψ : Profile)
    {z : Chart n} (e : z.1.1≠0) (a : z∈wedge b) (R : ℝ) :
    sliceInt b (tube y f ψ R) z =
      fiber (fun v => f (place b z v)) ψ (lineSlope y b z) (rootAt y b z) R := by
  rw [sliceInt,Set.indicator_of_mem a,fiber]
  simp only [tube,rootFormula p b e]

theorem sheetLimit (p : ∀ i, 0<y i) (b : Bool) (f : Weight (n+2)) {ψ : Profile}
    (e : (∫ t, ψ t)=1) :
    Tendsto (fun m => ∫ x in halfSpace b, tube y f ψ (stretchIndex m) x) atTop
      (𝓝 (∫ z in wedge b, surfaceQuotient y f b z)) := by
  obtain ⟨C,c,w⟩ := chartDecay f
  let D := (2*pivotY y b)⁻¹ * (∫ t, ‖ψ t‖) * C
  have v := pivotPos p b
  have j : 0≤∫ t, ‖ψ t‖ := integral_nonneg fun _ => norm_nonneg _
  have d : 0≤D := by unfold D;positivity
  simp_rw [←(halfIntegral b (tubeInt y f ψ _)).2]
  rw [←integral_indicator (wedgeMeas _)]
  apply tendsto_integral_of_dominated_convergence (fun z => D * stripe z)
    (fun m => (halfIntegral b (tubeInt y f ψ _)).1.aestronglyMeasurable) (stripeInt.const_mul D)
  · intro m
    filter_upwards [chartAE] with z h
    by_cases a : z∈wedge b
    · rw [sliceFiber p b f ψ h a]
      apply (fiberBound (slopeNonzero p b h) (stretchPos m) _ ψ (w b z)).trans
      rw [stripeValue b a,lineSlope,abs_mul,abs_of_pos (by positivity : 0<2*pivotY y b),mul_inv]
      unfold D
      exact le_of_eq (by ring)
    rw [sliceInt,Set.indicator_of_notMem a,norm_zero]
    exact mul_nonneg d (stripeNonneg _)
  filter_upwards [chartAE] with z h
  by_cases a : z∈wedge b
  · simp_rw [Set.indicator_of_mem a,sliceFiber p b f ψ h a]
    exact fiberLimit (slopeNonzero p b h) _ e (f.continuous.comp (placeContLast b z)) (w b z)
  simp only [sliceInt,Set.indicator_of_notMem a]
  exact tendsto_const_nhds

#print axioms sliceFiber
#print axioms sheetLimit
end BoxCount
