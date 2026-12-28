import EscapeTheorem

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ}

def numeratorList (n A k : ℕ) :=
  (marks n A k).take (2^bitBudget (n+1) k)

def arithmeticCondition (y : Ratios (n+1)) :=
  ∀ A : ℕ, ∀ᶠ k in atTop, ∀ p ∈ numeratorList n A k,
    ∃ i, 1≤|(2:ℝ)^k*y i-p i|

theorem cornerDistance (k : ℕ) (p : ℤ) (x : ℝ) :
    1/(2:ℝ)^k≤|x-p/(2:ℝ)^k| ↔ 1≤|(2:ℝ)^k*x-p| := by
  have u : (0:ℝ)<2^k := by positivity
  rw [div_le_iff₀ u]
  have e : |x-p/(2:ℝ)^k| * 2^k=|(2:ℝ)^k*x-p| := by
    calc
      _ = |x-p/(2:ℝ)^k| * |(2:ℝ)^k| := by rw [abs_of_pos u]
      _ = _ := by rw [←abs_mul];congr 1;field_simp
  rw [e]

theorem arithmeticIff {y : Ratios (n+1)} : arithmeticCondition y ↔ rankAvoidance y := by
  constructor
  · intro h A
    filter_upwards [h A] with k e
    intro i a r
    have v : i.2.val < 2^bitBudget (n+1) k := i.2.isLt.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ i.1.isLt))
    unfold rankDecoder at r
    cases w : (marks n A k)[i.2.val]? with
    | none => simp [w] at r
    | some p =>
      rw [w,Option.map_some,Option.some.injEq] at r
      subst a
      have z : p∈numeratorList n A k := List.mem_iff_getElem?.mpr
        ⟨i.2.val,by rw [numeratorList,List.getElem?_take,ite_eq_left v,w]⟩
      obtain ⟨j,t⟩ := e p z
      refine ⟨j,?_⟩
      simp only [atCorner,Nat.cast_pow,Nat.cast_ofNat,cornerDistance]
      exact t
  · intro h A
    filter_upwards [h A] with k e
    intro p hp
    obtain ⟨j,t⟩ := List.mem_iff_getElem?.mp hp
    rw [numeratorList,List.getElem?_take] at t
    split at t
    · next v =>
      let i : Programs (n+1) k :=
        ⟨⟨bitBudget (n+1) k,Nat.lt_succ_self _⟩,⟨j,v⟩⟩
      have q : rankDecoder n A k i=some (atCorner k p) := by
        change ((marks n A k)[j]?).map (atCorner k)=_
        rw [t];rfl
      obtain ⟨s,r⟩ := e i _ q
      simp only [atCorner,Nat.cast_pow,Nat.cast_ofNat,cornerDistance] at r
      exact ⟨s,r⟩
    · contradiction

theorem arithmeticFull (n : ℕ) : ∀ᵐ y : Ratios (n+1), arithmeticCondition y :=
  (ranksAlmostEverywhere n).mono (fun _ r => arithmeticIff.mpr r)

theorem rectangularEscape {x : Ratios (n+1)} {b : ℝ} (hn : 2≤n)
    (hx : ∀ i, 0<x i) (hb : 0<b) (r : arithmeticCondition (ratios x b)) :
    escapeClaim x b := escapeByRanks hn hx hb (arithmeticIff.mp r)

#print axioms cornerDistance
#print axioms arithmeticIff
#print axioms arithmeticFull
#print axioms rectangularEscape
end BoxCount
