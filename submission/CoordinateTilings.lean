import Quadrature

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def scalarTiles : Tiling ℝ ℤ where
  lift := fun z => z
  cell := Set.Ico 0 1
  measurable := measurableSet_Ico
  unitVol := by simp
  small := fun x h => by rw [Real.norm_eq_abs,abs_of_nonneg h.1];exact h.2.le
  unique := by
    intro x
    have e (i : ℤ) : x-i ∈ Set.Ico (0:ℝ) 1 ↔ ⌊x⌋=i := by
      rw [Set.mem_Ico,Int.floor_eq_iff]
      constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
    exact ⟨⌊x⌋,(e _).mpr rfl,fun i h => ((e i).mp h).symm⟩

def pairTiles : Tiling (ℝ × ℝ) ModePair where
  lift := fun z => (scalarTiles.lift z.1,scalarTiles.lift z.2)
  cell := scalarTiles.cell ×ˢ scalarTiles.cell
  measurable := scalarTiles.measurable.prod scalarTiles.measurable
  unitVol := by
    change (volume.prod volume) _ = _
    rw [Measure.prod_prod,scalarTiles.unitVol,one_mul]
  small := by
    intro u h
    rw [Prod.norm_def,max_le_iff]
    exact ⟨scalarTiles.small _ h.1,scalarTiles.small _ h.2⟩
  unique := by
    intro x
    obtain ⟨i,hi,ui⟩ := scalarTiles.unique x.1
    obtain ⟨j,hj,uj⟩ := scalarTiles.unique x.2
    exact ⟨(i,j),⟨hi,hj⟩,fun k h => Prod.ext (ui _ h.1) (uj _ h.2)⟩

def piTiles {E I : Type} [NormedAddCommGroup E] [MeasureSpace E] [SigmaFinite (volume : Measure E)]
    (g : Tiling E I) (d : ℕ) : Tiling (Fin d → E) (Fin d → I) where
  lift := fun z i => g.lift (z i)
  cell := Set.univ.pi fun _ => g.cell
  measurable := (measurableSet_pi (Set.countable_univ)).mpr (.inl (fun _ _ => g.measurable))
  unitVol := by rw [volume_pi_pi];simp [g.unitVol]
  small := by
    intro u h
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => g.small _ (h i (Set.mem_univ _))
  unique := by
    intro x
    choose z p w using fun i => (g.unique (x i))
    exact ⟨z,fun i _ => p i,fun y h => funext (fun i => w i _ (h i (Set.mem_univ _)))⟩

theorem spaceDimension (d : ℕ) : Module.finrank ℝ (Space d)=d+d := by
  simp [Space,Module.finrank_pi_fintype,Module.finrank_prod,Nat.mul_two]

#print axioms spaceDimension
end BoxCount
