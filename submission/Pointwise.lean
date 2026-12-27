import RankMargin

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {D : ℕ}

/-- The mesh subsequence tends to infinity. -/
theorem mesh_large (D : ℕ) : Tendsto (fun l => meshBlock D*l) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop a] with l hl
  exact hl.trans (Nat.le_mul_of_pos_left _ (by unfold meshBlock;omega))

theorem rank_exclusion {d : Decoder D} (hD : 0<D) {H : ℕ} {tag : Fin (2^H)}
    {L : ℕ → List (Fin D → ℤ)} (reader : readsList d H tag L) (C : ℕ)
    (size : ∀ᶠ l in atTop, (L (meshBlock D*l)).length*2^(l/2)≤2^(D*(meshBlock D*l)+C))
    {x : RatioPoint D} (r : restricted d x) :
    ∀ᶠ l in atTop, corner (meshBlock D*l) x ∉ L (meshBlock D*l) := by
  filter_upwards [(mesh_large D).eventually reader,(mesh_large D).eventually r,
    size,eventually_ge_atTop (10*(C+H+2))] with l t u c z
  have b := rankCapacity hD C H l _ z c
  let k := meshBlock D*l
  intro e
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp e
  let j : Fin (2^(bitBudget D k-H)) := ⟨i.val,lt_of_lt_of_le i.isLt b.2⟩
  have h : d k (rankCode D k H tag b.1 j)=some (atCorner k (corner k x)) := by
    have v := t b.1 j i.isLt
    exact v.trans (congrArg (fun p => some (atCorner k p)) hi)
  obtain ⟨m,hm⟩ := u _ _ h
  exact (not_le.mpr (cornerClose k x m)) hm

def gridPoint (k : ℕ) (p : Fin D → ℤ) : RatioPoint D := fun i => (p i:ℝ)/2^k

theorem score_bound {d : Decoder D} (hD : 0<D) {H : ℕ} {tag : Fin (2^H)}
    {L : ℕ → List (Fin D → ℤ)} (reader : readsList d H tag L) (C : ℕ)
    (size : ∀ᶠ l in atTop, (L (meshBlock D*l)).length*2^(l/2)≤2^(D*(meshBlock D*l)+C))
    {x : RatioPoint D} (r : restricted d x)
    (score : ℕ → RatioPoint D → ℝ) (estimate : ℕ → (Fin D → ℤ) → ℝ)
    (E : ℕ → ℝ) (large : ∀ᶠ l in atTop, 3≤E l)
    (error : ∀ᶠ l in atTop, let k := meshBlock D*l
                             let p := corner k x
                             |score l x-score l (gridPoint k p)|≤1 ∧
                             |score l (gridPoint k p)-estimate l p|≤1)
    (mark : ∀ᶠ l in atTop, let k := meshBlock D*l
                            let p := corner k x
                            (⌈E l⌉:ℝ)≤estimate l p → p ∈ L k) :
    ∀ᶠ l in atTop, score l x ≤ 2*E l := by
  filter_upwards [rank_exclusion hD reader C size r,large,error,mark] with l a b c e
  have u := lt_of_not_ge (mt e a)
  have v := (abs_le.mp c.1).2
  have w := (abs_le.mp c.2).2
  have := Int.ceil_lt_add_one (E l)
  linarith

#print axioms mesh_large
#print axioms rank_exclusion
#print axioms score_bound
end BoxCount
