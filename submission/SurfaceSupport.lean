import SurfaceMetric

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {y : Ratios (n+2)}

theorem surfaceSupport (p : ∀ i, 0<y i) :
    ∀ᵐ x ∂coneSurface y, (boxQ y).value x=0 ∧ 0<gradientSize y x := by
  have h (b : Bool) :
      ∀ᵐ x ∂patchMeasure y b, (boxQ y).value x=0 ∧ 0<gradientSize y x := by
    apply (ae_map_iff (sheetMeas y b).aemeasurable _).mpr
    · apply (ae_withDensity_iff (f:=fun z => (areaWeight y b z : ENNReal))
        (by have := areaMeas y b;fun_prop)).mpr
      filter_upwards [ae_restrict_mem (patchMeas n b)] with z t _
      exact ⟨sheetCone p b t.2,normalPos p b t.2⟩
    exact ((formCont y).measurable (measurableSet_singleton 0)).inter
      (measurableSet_lt measurable_const (gradientContinuous y).measurable)
  exact ae_add_measure_iff.mpr ⟨h _,h _⟩

def surfaceCertificate (y : Ratios (n+2)) : Prop :=
  Measure.hausdorffMeasure ((2:ℝ)*(n+2)-1) (exceptional n)=0 ∧
  Disjoint (facePiece y false) (facePiece y true) ∧
  facePiece y false ∪ facePiece y true = {x | (boxQ y).value x=0} \ exceptional n ∧
  (∀ b : Bool, Set.BijOn (sheet y b) (patch n b) (facePiece y b) ∧
    ∀ z∈patch n b, DifferentiableAt ℝ (sheet y b) z ∧
      0<(areaMatrix (sheet y b) z).det ∧
      areaFactor y b z = Real.sqrt (areaMatrix (sheet y b) z).det) ∧
  (∀ᵐ x ∂coneSurface y, (boxQ y).value x=0 ∧ 0<gradientSize y x)

theorem coneGeometry (p : ∀ i, 0<y i) : surfaceCertificate y :=
  ⟨exceptionNull n,(coneCover y).1,(coneCover y).2,
    fun b => ⟨chartBijection p b,fun _ t => surfaceElement p b t.2⟩,surfaceSupport p⟩

#print axioms surfaceSupport
#print axioms coneGeometry
end BoxCount
