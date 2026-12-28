import ChartSector

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ}

def sliceInt (b : Bool) (g : Space (n+2) → ℂ) :=
  (wedge b).indicator (fun z => ∫ v, g (place b z v))

theorem halfIntegral (b : Bool) {g : Space (n+2) → ℂ} (h : Integrable g) :
    Integrable (sliceInt b g) ∧ (∫ z, sliceInt b g z) = ∫ x in halfSpace b, g x := by
  let G := (halfSpace b).indicator g
  have r : Integrable G := h.indicator (halfMeas _)
  have t := ((placeVolume b).integrable_comp r.aestronglyMeasurable).mpr r
  have j : sliceInt b g = fun z => ∫ v, G (place b z v) := by
    funext z
    by_cases a : z∈wedge b
    · simp only [sliceInt,G,Set.indicator_of_mem a,
        Set.indicator_of_mem ((wedgeEquiv b z _).mpr a)]
    simp only [sliceInt,G,Set.indicator_of_notMem a,
      Set.indicator_of_notMem (mt (wedgeEquiv b z _).mp a),integral_zero]
  rw [j]
  refine ⟨t.integral_prod_left,?_⟩
  refine (integral_prod _ t).symm.trans ?_
  have e := integral_map (placeVolume (n:=n) b).measurable.aemeasurable
    (f:=G) (by rw [(placeVolume b).map_eq];exact r.aestronglyMeasurable)
  rw [(placeVolume b).map_eq,show G=(halfSpace b).indicator g from rfl,
    integral_indicator (halfMeas _)] at e
  exact e.symm

#print axioms halfIntegral
end BoxCount
