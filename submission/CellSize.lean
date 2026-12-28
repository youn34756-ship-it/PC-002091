import DyadicTail

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {D : ℕ} {A : ℝ}

def gridCell (k : ℕ) (p : Fin D → ℤ) :=
  Set.univ.pi fun i => Set.Ioc ((p i:ℝ)/2^k) (((p i:ℝ)+1)/2^k)

theorem cellMeas (k : ℕ) (p : Fin D → ℤ) :
    MeasurableSet (gridCell k p) := MeasurableSet.pi Set.countable_univ
      (fun _ _ => measurableSet_Ioc)

theorem cellSize {k : ℕ} {p : Fin D → ℤ} (u : gridCell k p ⊆ ratioBox A D) :
    (ratioLaw A D).real (gridCell k p)=1/2^(D*k) := by
  rw [law_restrict,measureReal_restrict_apply (cellMeas k p),Set.inter_eq_left.mpr u,
    measureReal_def,volume_pi,gridCell,Measure.pi_pi,ENNReal.toReal_prod]
  have e (i : Fin D) : (volume (Set.Ioc ((p i:ℝ)/2^k) (((p i:ℝ)+1)/2^k))).toReal =
      1/(2:ℝ)^k := by
    rw [Real.volume_Ioc,add_div,add_sub_cancel_left,ENNReal.toReal_ofReal (by positivity)]
  simp only [e,prod_const,card_univ,Fintype.card_fin,div_pow,one_pow,←pow_mul,Nat.mul_comm k D]

theorem gridDisjoint (k : ℕ) (p q : Fin D → ℤ) (h : p≠q) :
    Disjoint (gridCell k p) (gridCell k q) := by
  apply Set.disjoint_left.mpr
  intro x hp hq
  apply h
  funext i
  have a := (hp i trivial).1.trans_le (hq i trivial).2
  have b := (hq i trivial).1.trans_le (hp i trivial).2
  have e := (div_lt_div_iff_of_pos_right (by positivity : 0<(2:ℝ)^k)).mp a
  have f := (div_lt_div_iff_of_pos_right (by positivity : 0<(2:ℝ)^k)).mp b
  have j : p i<q i+1 := by exact_mod_cast e
  have l : q i<p i+1 := by exact_mod_cast f
  omega

theorem gridPacking {k : ℕ} {S : Set (Ratios D)} {P : Finset (Fin D → ℤ)}
    (cells : ∀ p ∈ P, gridCell k p ⊆ ratioBox A D ∩ S) :
    (P.card:ℝ)/2^(D*k) ≤ (ratioLaw A D).real S := by
  have d : (P:Set (Fin D → ℤ)).PairwiseDisjoint (gridCell k) :=
    fun p _ q _ e => gridDisjoint k p q e
  have u : (⋃ p ∈ P, gridCell k p) ⊆ S :=
    Set.iUnion₂_subset (fun p hp => (cells p hp).trans Set.inter_subset_right)
  apply le_trans _ (measureReal_mono (μ:=ratioLaw A D) u)
  rw [measureReal_biUnion_finset d (fun p _ => cellMeas _ p)]
  rw [sum_congr rfl (g:=fun _ => 1/(2:ℝ)^(D*k))
    (fun p hp => cellSize ((cells p hp).trans Set.inter_subset_left)),sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

#print axioms cellMeas
#print axioms cellSize
#print axioms gridDisjoint
#print axioms gridPacking
end BoxCount
