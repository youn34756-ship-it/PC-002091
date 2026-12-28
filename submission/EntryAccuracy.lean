import PrecisionBudget

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def letterPrecision (f : LetterRoutine) (n l : ℕ) :=
  ∀ w : Letter n (2^l), ∀ q : ℚ,
    ‖readLetter w q-embedQ (f n l (raw w) q)‖≤timeStep n l

variable {n l A : ℕ} {f : LetterRoutine}

theorem letterTracks (d : letterPrecision f n l) (w : Letter n (2^l)) :
    Tracks (sizeAt l) (lipAt l) (stepQ n l) (readLetter w) (f n l (raw w)) := by
  have p : 0<smallExponent (n+2) := by unfold smallExponent;positivity
  have u : smallExponent (n+2)≤1/4 := by
    unfold smallExponent
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨C,k⟩ := uniformProfile p u
  have h : 1≤(2:ℝ)^l := one_le_pow₀ (by norm_num)
  have r := k _ h _ (letterValid w)
  refine ⟨r.1,?_,?_,?_,r.2.2.2.1⟩
  · intro t;unfold sizeAt;nlinarith [r.2.2.1 t]
  · rw [stepQcast];exact d w
  · intro q
    have e := norm_sub_norm_le (embedQ (f n l (raw w) q)) (readLetter w q)
    rw [norm_sub_rev] at e
    have b : timeStep n l ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    unfold sizeAt
    nlinarith [d w q,r.2.2.1 q]

theorem entryAccuracy (d : letterPrecision f n l) (a : 1≤A)
    (u : 3*(errorAt n l A+timeStep n l)*rangeBound n l≤1)
    {p : Fin (n+1) → ℤ} (v : inGrid A (meshBlock (n+1)*l) p) (i : ScoreIndex n l) :
    |scoreValue i (gridPoint (meshBlock (n+1)*l) p)-
      (entryQ f n l (freqLimit n (2^l)) (depthAt n l) p i:ℝ)| ≤ 1 := by
  rcases i with ⟨w,j⟩
  let F := decodeFactors w
  let g := readLetter w.2
  let V := fun j => f n l (raw (w.1 j))
  let z := f n l (raw w.2)
  have k : ∀ j, Tracks (sizeAt l) (lipAt l) (stepQ n l) (F j) (V j) :=
    fun j => letterTracks d (w.1 j)
  have b : Tracks (sizeAt l) (lipAt l) (stepQ n l) g z := letterTracks d w.2
  have hm : 0≤sizeAt l := by unfold sizeAt;positivity
  have hl : 0≤lipAt l := by unfold lipAt;positivity
  have h := stepQpos n l
  have ha : 1≤(A:ℝ) := by exact_mod_cast a
  have s := gridQsize v
  cases j with
  | none =>
    have e := shortError k b hm hl h ha s (durationEq n l)
    rw [gridQreal,startQcast,stepQcast] at e
    have t := durationEq n l
    rw [startQcast,stepQcast] at t
    have q : (duration n l:ℝ)*timeStep n l≤rangeBound n l :=
      by linarith [(earlyTimes n l).1,(earlyTimes n l).2.2]
    exact e.trans (budgetUse ha u q).1
  | some j =>
    have e := longError k b hm hl h ha s (tickSpan n l) j.val
    rw [gridQreal,stepQcast] at e
    have q : (j.val:ℝ)*timeStep n l≤rangeBound n l :=
      by linarith [(stepTimes n l j.val (Nat.le_of_lt_succ j.isLt)).2]
    exact e.trans (budgetUse ha u q).2

#print axioms letterTracks
#print axioms entryAccuracy
end BoxCount
