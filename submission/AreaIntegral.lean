import SurfaceMeasure

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {y : Ratios (n+2)}

theorem patchIntegrate (p : ∀ i, 0<y i) (f : Weight (n+2)) (b : Bool) :
    Integrable (coneIntegrand y f) (patchMeasure y b) ∧
    (∫ x, coneIntegrand y f x ∂patchMeasure y b) = ∫ z in wedge b, surfaceQuotient y f b z := by
  have a := sheetMeas y b
  have c := coneMeas y f
  have d := areaMeas y b
  have e : (fun z => (areaWeight y b z : ℝ) • coneIntegrand y f (sheet y b z))
      =ᵐ[volume.restrict (wedge b)] surfaceQuotient y f b := by
    filter_upwards [ae_restrict_of_ae chartAE] with z h
    rw [areaWeight,Real.coe_toNNReal _ (areaPos _ _ _).le,graphArea p f b h]
  rw [patchMeasure,integrable_map_measure c.aestronglyMeasurable a.aemeasurable,
    integral_map a.aemeasurable c.aestronglyMeasurable,areaLaw,
    Measure.restrict_congr_set (patchAE n b),
    integrable_withDensity_iff_integrable_coe_smul₀ d.aemeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun z => (areaWeight y b z : ENNReal)) by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.coe_lt_top)]
  refine ⟨(quotientInt p f b).congr ?_,integral_congr_ae ?_⟩
  · exact e.symm
  simpa only [ENNReal.coe_toReal] using e

theorem densityIdentity (h : 3≤n+2) (p : ∀ i, 0<y i) (f : Weight (n+2)) :
    Integrable (coneIntegrand y f) (coneSurface y) ∧ oscillatoryMass y f=coneDensity y f := by
  obtain ⟨i,u⟩ := patchIntegrate p f false
  obtain ⟨j,v⟩ := patchIntegrate p f true
  refine ⟨integrable_add_measure.mpr ⟨i,j⟩,?_⟩
  rw [coneDensity,coneSurface,integral_add_measure i j,u,v,coneIntegral h p f,chartMass]

#print axioms patchIntegrate
#print axioms densityIdentity
end BoxCount
