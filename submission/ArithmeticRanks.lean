import Evaluator

open MeasureTheory Filter Finset
namespace BoxCount

def rankDecoder (n A : ℕ) : Decoder (n+1) := fun k i =>
  ((marks n A k)[i.2.val]?).map (atCorner k)

def rankAvoidance {n : ℕ} (x : Ratios (n+1)) :=
  ∀ A : ℕ, restricted (rankDecoder n A) x

theorem rankReader (n A : ℕ) :
    readsList (rankDecoder n A) 0 ⟨0,by decide⟩ (marks n A) := by
  refine Eventually.of_forall ?_
  intro k h j u
  simp only [rankDecoder,rankCode,zero_mul,zero_add,List.getElem?_eq_getElem u]
  rfl

theorem ranksAlmostEverywhere (n : ℕ) :
    ∀ᵐ x : Ratios (n+1), rankAvoidance x := by
  unfold rankAvoidance
  exact ae_all_iff.mpr fun A => fullMeasure (rankDecoder n A) (by omega)

theorem rankEndpoints {n : ℕ} {x : Ratios (n+1)} (hn : 2≤n)
    (g : ∀ i, 0≤x i) (r : rankAvoidance x) :
    ∀ᶠ l in atTop, ∀ w : ProductCode n (2^l),
      earlyScore (decodeFactors w) (readLetter w.2) (startTime l) 1 x ≤ 2*threshold n l ∧
      ∀ t : ℝ, 1≤t → t≤1+2^⌈((n:ℝ)+1/10)*l⌉₊ →
        ‖deviation (decodeFactors w) (readLetter w.2) 1 t x‖ ≤ 3*threshold n l := by
  obtain ⟨A,h⟩ := exists_nat_gt (univ.sup' univ_nonempty x)
  have p (i : Fin (n+1)) := lt_of_le_of_lt (le_sup' x (mem_univ i)) h
  have t : 0<(A:ℝ) := (g 0).trans_lt (p 0)
  exact decodedEndpoints hn (by exact_mod_cast t : 0<A) (rankReader n A)
    (fun i => ⟨g i,p i⟩) (r A)

#print axioms rankReader
#print axioms ranksAlmostEverywhere
#print axioms rankEndpoints
end BoxCount
