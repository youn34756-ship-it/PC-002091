import ProgramAccuracy

open MeasureTheory Filter Finset
namespace BoxCount

def squaredQ (N : ℕ) (s : ℚ) (q : ℕ) : ℚ :=
  if q=0 then (1/(N:ℚ))^2 else
  (((q:ℚ)/N)^2 + (N*((q:ℚ)*s-round ((q:ℚ)*s)))^2)⁻¹

def maxSquaredQ (N : ℕ) (s : ℚ) : ℚ :=
  (range (N^2+1)).sup' ⟨0,mem_range.mpr (by omega)⟩ (squaredQ N s)

theorem floorIntCast (x : ℚ) : ⌊(x:ℝ)⌋=⌊x⌋ := by
  rw [Int.floor_eq_iff]
  exact ⟨by exact_mod_cast Int.floor_le x, by exact_mod_cast Int.lt_floor_add_one x⟩

theorem roundCast (x : ℚ) : round (x:ℝ)=round x := by
  rw [round_eq,round_eq]
  simpa using floorIntCast (x+1/2)

theorem squaredCast (N : ℕ) (s : ℚ) (q : ℕ) :
    (squaredQ N s q:ℝ) = candidate N s q ^ 2 := by
  unfold squaredQ candidate
  by_cases h : q=0
  · simp [h]
  simp only [ite_eq_right h,rowInv,inv_pow,rowLen_sq]
  have e := roundCast (q*s)
  push_cast at e ⊢
  rw [e]

theorem maxSquaredCast (N : ℕ) (s : ℚ) :
    (maxSquaredQ N s:ℝ)=latticeMax N s ^ 2 := by
  have u : choices (N:ℝ) = range (N^2+1) := by
    rw [choices,←Nat.cast_pow,Nat.floor_natCast]
  have v (q : ℕ) : 0≤candidate N s q := by
    unfold candidate rowInv rowLen
    split <;> positivity
  apply le_antisymm
  · obtain ⟨q,hq,e⟩ := exists_mem_eq_sup' (s:=range (N^2+1))
      ⟨0,mem_range.mpr (by omega)⟩ (squaredQ N s)
    rw [maxSquaredQ,e,squaredCast]
    exact pow_le_pow_left₀ (v _) (le_sup' (candidate N s) (u.symm ▸ hq : q ∈ choices N)) _
  · obtain ⟨q,hq,e⟩ := maxChosen N s
    rw [e,←squaredCast]
    rw [u] at hq
    exact_mod_cast (show squaredQ N s q ≤ maxSquaredQ N s from le_sup' _ hq)

#print axioms floorIntCast
#print axioms roundCast
#print axioms squaredCast
#print axioms maxSquaredCast
end BoxCount
