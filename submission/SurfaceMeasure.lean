import ConeJacobian

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ}

def areaWeight (y : Ratios (n+2)) (b : Bool) (z : Chart n) := (areaFactor y b z).toNNReal

def areaLaw (y : Ratios (n+2)) (b : Bool) :=
  (volume.restrict (patch n b)).withDensity (fun z => ↑(areaWeight y b z))

def patchMeasure (y : Ratios (n+2)) (b : Bool) := Measure.map (sheet y b) (areaLaw y b)

/-- Euclidean hypersurface area on the null cone via two disjoint graph patches. -/
def coneSurface (y : Ratios (n+2)) := patchMeasure y false + patchMeasure y true

def coneDensity (y : Ratios (n+2)) (f : Weight (n+2)) :=
  ∫ x, coneIntegrand y f x ∂coneSurface y

theorem areaMeas (y : Ratios (n+2)) (b : Bool) : Measurable (areaWeight y b) := by
  have j (i : Directions n) : Measurable (fun z => slopes y b z i) := by
    have u : Continuous (fun a : Chart n →L[ℝ] ℝ => a (baseAxis i)) := by fun_prop
    exact u.measurable.comp (measurable_fderiv ℝ (rootAt y b))
  unfold areaWeight areaFactor
  simp only [chartDet]
  fun_prop

theorem sheetMeas (y : Ratios (n+2)) (b : Bool) : Measurable (sheet y b) := by
  have c : Measurable (lineSlope y b) := by unfold lineSlope;fun_prop
  have e : Measurable (residue y b) := by
    have t := (formCont (tailY y)).measurable
    unfold residue;fun_prop
  exact (placeCont b).measurable.comp (measurable_id.prodMk (e.neg.div c))

theorem gradientContinuous {m : ℕ} (y : Ratios m) : Continuous (gradientSize y) := by
  unfold gradientSize
  simp only [gradientFormula]
  fun_prop

theorem coneMeas (y : Ratios (n+2)) (f : Weight (n+2)) : Measurable (coneIntegrand y f) :=
  f.continuous.measurable.div (Complex.continuous_ofReal.comp (gradientContinuous y)).measurable

theorem patchAE (n : ℕ) (b : Bool) : (patch n b) =ᵐ[volume] wedge b := by
  filter_upwards [chartAE] with z h
  exact propext (show z∈wedge b ∧ z.1.1≠0 ↔ z∈wedge b from and_iff_left h)

#print axioms areaMeas
#print axioms sheetMeas
#print axioms gradientContinuous
#print axioms coneMeas
#print axioms patchAE
end BoxCount
