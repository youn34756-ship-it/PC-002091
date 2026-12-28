import CountReduction

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

structure Tiling (E I : Type) [NormedAddCommGroup E] [MeasureSpace E] where
  lift : I → E
  cell : Set E
  measurable : MeasurableSet cell
  unitVol : volume cell = 1
  small : ∀ u∈cell, ‖u‖≤1
  unique : ∀ x : E, ∃! i, x-lift i ∈ cell

variable {E I : Type} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] [Countable I]


def tile (g : Tiling E I) (i : I) := {x | x-g.lift i ∈ g.cell}

omit [Measure.IsAddHaarMeasure (volume : Measure E)] [Countable I] in
theorem tileMeas (g : Tiling E I) (i : I) : MeasurableSet (tile g i) :=
  (continuous_id.sub continuous_const).measurable g.measurable

omit [Countable I] in
theorem tileIntegral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Tiling E I) (f : E → F) (i : I) :
    (∫ x in tile g i, f x) = ∫ u in g.cell, f (g.lift i + u) := by
  rw [←integral_indicator (tileMeas g i),←integral_indicator g.measurable,
    ←integral_add_left_eq_self ((tile g i).indicator f) (g.lift i)]
  apply integral_congr_ae
  filter_upwards with u
  have a : g.lift i+u ∈ tile g i ↔ u∈g.cell := by
    change g.lift i+u-g.lift i ∈ g.cell ↔ _
    rw [add_sub_cancel_left]
  by_cases v : u∈g.cell
  · rw [Set.indicator_of_mem (a.mpr v),Set.indicator_of_mem v]
  · rw [Set.indicator_of_notMem (mt a.mp v),Set.indicator_of_notMem v]

theorem tilingIntegral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Tiling E I) {f : E → F} (h : Integrable f) :
    HasSum (fun i => ∫ u in g.cell, f (g.lift i + u)) (∫ x, f x) := by
  have d : Pairwise (Function.onFun Disjoint (tile g)) := by
    intro i j ne
    exact Set.disjoint_left.mpr (fun x hi hj => ne ((g.unique x).unique hi hj))
  have e : ⋃ i, tile g i = Set.univ := Set.eq_univ_of_forall fun x =>
    Set.mem_iUnion.mpr (g.unique x).exists
  have v := hasSum_integral_iUnion (tileMeas g) d h.integrableOn
  simp_rw [e,setIntegral_univ,tileIntegral] at v
  exact v

#print axioms tileMeas
#print axioms tileIntegral
#print axioms tilingIntegral
end BoxCount
