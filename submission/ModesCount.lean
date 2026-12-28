import LocalDivisor

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem divisorSaving {e : ℝ} (he : 0<e) :
    ∃ C : ℝ, 1≤C ∧ ∀ n : ℕ, n≠0 → (n.divisors.card:ℝ) ≤ C*(n:ℝ)^e := by
  obtain ⟨P,hP⟩ := cutoff he
  let K := 1+1/((2:ℝ)^e-1)
  have hK : 1≤K := by
    have u : 0<(2:ℝ)^e-1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) he)
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨K^P,one_le_pow₀ hK,fun n hn => ?_⟩
  have b : (n.primeFactors.filter (· < P)).card ≤ P := by
    apply le_trans (card_le_card (t:=range P) ?_) (le_of_eq (card_range P))
    exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
  have c : ∏ p ∈ n.primeFactors, (if p<P then K else 1) ≤ K^P := by
    rw [←prod_filter,prod_const]
    exact pow_le_pow_right₀ hK b
  rw [Nat.card_divisors hn,Nat.cast_prod,←divisorFactorization n hn e]
  apply le_trans _ (mul_le_mul_of_nonneg_right c (by positivity))
  rw [←prod_mul_distrib]
  apply prod_le_prod₀ (by intros;positivity)
  intro p hp
  push_cast
  split
  · exact localSmall he (Nat.prime_of_mem_primeFactors hp).two_le _
  · rw [one_mul];exact localLarge (hP p (by omega)) _

abbrev ModePair := ℤ × ℤ

def frequency (z : ModePair) := z.1^2-z.2^2

def multiplicity (I : Finset ModePair) (n : ℤ) :=
  (I.filter (fun z => frequency z=n)).card

theorem nonzeroModes (I : Finset ModePair) {n : ℤ} (hn : n≠0) :
    multiplicity I n ≤ 2*n.natAbs.divisors.card := by
  let tag (z : ModePair) := (decide (z.1-z.2 < 0), (z.1-z.2).natAbs)
  have h : multiplicity I n ≤ ((univ : Finset Bool) ×ˢ n.natAbs.divisors).card := by
    apply card_le_card_of_injOn tag
    · intro z hz
      have e := (mem_filter.mp hz).2
      refine mem_product.mpr ⟨mem_univ _,Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr ?_,by omega⟩⟩
      exact ⟨z.1+z.2,e.symm.trans (factorPair _ _)⟩
    · intro x hx y hy t
      have ex := (mem_filter.mp hx).2
      have ey := (mem_filter.mp hy).2
      simp only [tag,Prod.mk.injEq,decide_eq_decide] at t
      have u := divisorUnique (ex.trans ey.symm) (ex ▸ hn : frequency x≠0) (by omega)
      exact Prod.ext u.1 u.2
  simpa using h

def squarePairs (R : ℕ) : Finset ModePair :=
  let S := Icc (-(R:ℤ)) (R:ℤ)
  S ×ˢ S

theorem squareSize (R : ℕ) : (squarePairs R).card=(2*R+1)^2 := by
  simp only [squarePairs,card_product,Int.card_Icc,sq]
  congr 1 <;> omega

theorem zeroModes (R : ℕ) : multiplicity (squarePairs R) 0 ≤ 2*(2*R+1) := by
  let tag (z : ModePair) := (decide (z.1=z.2),z.1)
  have h : multiplicity (squarePairs R) 0 ≤ ((univ : Finset Bool) ×ˢ Icc (-(R:ℤ)) R).card := by
    apply card_le_card_of_injOn tag
    · exact fun z hz => mem_product.mpr ⟨mem_univ _,(mem_product.mp (mem_filter.mp hz).1).1⟩
    · intro x hx y hy e
      have a := zeroFrequency.mp (mem_filter.mp hx).2
      have b := zeroFrequency.mp (mem_filter.mp hy).2
      simp only [tag,Prod.mk.injEq,decide_eq_decide] at e
      exact Prod.ext e.2 (by omega)
  simp only [card_product,card_univ,Fintype.card_bool,Int.card_Icc] at h
  omega

#print axioms divisorSaving
#print axioms nonzeroModes
#print axioms squareSize
#print axioms zeroModes
end BoxCount
