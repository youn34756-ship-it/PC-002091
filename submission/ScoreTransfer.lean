import MarkRule

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n A H : ℕ} {f : Estimates n} {L : ℕ → List (Fin (n+1) → ℤ)}
    {d : Decoder (n+1)} {tag : Fin (2^H)} {x : Ratios (n+1)}

theorem pointwiseScore (hn : 2≤n) (hA : 0<A)
    (u : accurate A f) (v : enumerates A f L) (reader : readsList d H tag L)
    (g : ∀ i, 0≤x i ∧ x i<A) (r : restricted d x) :
    ∀ᶠ l in atTop, gridScore n l x ≤ 2*threshold n l := by
  obtain ⟨C,c⟩ := listCount hn (by exact_mod_cast hA : 0<(A:ℝ)) (markedInside hn u v)
  apply score_bound (by omega) reader C c r (gridScore n) (fun l p => f l p) (threshold n)
  · filter_upwards [levelLarge hn] with l t
    unfold threshold
    linarith
  · filter_upwards [u,gridStability n] with l e s
    exact ⟨s _ _ (cornerEstimate l x),e _ (gridForPoint g _)⟩
  · filter_upwards [v] with l e
    exact fun h => (e.2 _).mpr ⟨gridForPoint g _,h⟩

theorem pointwiseTests (hn : 2≤n) (hA : 0<A)
    (u : accurate A f) (v : enumerates A f L) (reader : readsList d H tag L)
    (g : ∀ i, 0≤x i ∧ x i<A) (r : restricted d x) :
    ∀ᶠ l in atTop, ∀ w : ProductCode n (2^l),
      earlyScore (decodeFactors w) (readLetter w.2) (startTime l) 1 x ≤ 2*threshold n l ∧
      ∀ j : ℕ, j≤2^depthAt n l →
        ‖deviation (decodeFactors w) (readLetter w.2) 1 (1+(j:ℝ)*timeStep n l) x‖ ≤
          2*threshold n l := by
  filter_upwards [pointwiseScore hn hA u v reader g r] with l h
  intro w
  refine ⟨(scoreLe (n:=n) (l:=l) (w,none) x).trans h,?_⟩
  intro j hj
  exact (scoreLe (n:=n) (l:=l) (w,some ⟨j,Nat.lt_succ_of_le hj⟩) x).trans h

#print axioms pointwiseScore
#print axioms pointwiseTests
end BoxCount
