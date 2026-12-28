import HeightWave

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def periodMeasure := volume.restrict (Set.Ioc (0:ℝ) 1)

instance : IsFiniteMeasure periodMeasure := by unfold periodMeasure;infer_instance

def strip (q : ℕ) (r : ℝ) : Set ℝ :=
  {s | s∈Set.Ioc (0:ℝ) 1 ∧ ∃ p : ℤ, |(q:ℝ)*s-p|≤r}

def ends (q : ℕ) (r : ℝ) (i : ℕ) :=
  Set.Icc (((i:ℝ)-1)/q) (((i:ℝ)-1+r)/q) ∪ Set.Icc (((i:ℝ)-r)/q) ((i:ℝ)/q)

theorem strip_cover {q : ℕ} (hq : 0<q) (r : ℝ) :
    strip q r ⊆ ⋃ i ∈ Icc 1 q, ends q r i := by
  rintro s ⟨⟨a,b⟩,p,c⟩
  have h : (0:ℝ)<q := by exact_mod_cast hq
  let i := ⌈(q:ℝ)*s⌉₊
  have u : (q:ℝ)*s≤ i := Nat.le_ceil _
  have v : (i:ℝ)<q*s+1 := Nat.ceil_lt_add_one (by positivity)
  have w : i≤q := Nat.ceil_le.mpr (mul_le_of_le_one_right h.le b)
  have l : 0< i := Nat.ceil_pos.mpr (by positivity)
  refine Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨mem_Icc.mpr ⟨l,w⟩,?_⟩⟩
  obtain ⟨c1,c2⟩ := abs_le.mp c
  by_cases d : p< i
  · have t : (p:ℝ)≤(i:ℝ)-1 := by exact_mod_cast (show p≤(i:ℤ)-1 by omega)
    left
    exact ⟨(div_le_iff₀ h).mpr (by linarith),(le_div_iff₀ h).mpr (by linarith)⟩
  · have t : (i:ℝ)≤p := by exact_mod_cast (show (i:ℤ)≤p by omega)
    right
    exact ⟨(div_le_iff₀ h).mpr (by linarith),(le_div_iff₀ h).mpr (by linarith)⟩

theorem ends_volume {q : ℕ} (hq : 0<q) {r : ℝ} (hr : 0≤r) (i : ℕ) :
    periodMeasure.real (ends q r i) ≤ 2*r/q := by
  have z : periodMeasure.real (ends q r i) ≤ volume.real (ends q r i) := by
    unfold periodMeasure
    rw [measureReal_restrict_apply (by unfold ends;measurability)]
    exact measureReal_mono Set.inter_subset_left ((isCompact_Icc.union isCompact_Icc).measure_lt_top.ne)
  apply z.trans
  unfold ends
  apply (measureReal_union_le _ _).trans
  rw [Real.volume_real_Icc,Real.volume_real_Icc]
  have v : 0≤r/(q:ℝ) := by positivity
  convert add_le_add (le_of_eq (max_eq_left v)) (le_of_eq (max_eq_left v)) using 1
  · congr 2 <;> ring
  · ring

theorem strip_volume {q : ℕ} (hq : 0<q) {r : ℝ} (hr : 0≤r) :
    periodMeasure.real (strip q r) ≤ 2*r := by
  have p : (0:ℝ)<q := by exact_mod_cast hq
  apply (measureReal_mono (μ:=periodMeasure) (strip_cover hq r) (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (sum_le_sum (s:=Icc 1 q) (fun i _ => ends_volume hq hr i)).trans
  rw [sum_const,Nat.card_Icc,add_tsub_cancel_right,nsmul_eq_mul]
  exact le_of_eq (by field_simp)

#print axioms strip_cover
#print axioms ends_volume
#print axioms strip_volume
end BoxCount
