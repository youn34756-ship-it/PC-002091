import TrigRoutine

open MeasureTheory Filter Finset
namespace BoxCount

def baseQ (n l : ℕ) (r : RawLetter) (s : ℚ) : PairQ :=
  match r.2 with
  | none => (heightQ n l s,0)
  | some p => trigQ n l p.1 p.2 s

def letterQ : LetterRoutine := fun n l r s =>
  baseQ n l r (if r.1 then -s else s)

def scoresQ (n : ℕ) : Estimates n := evaluateQ letterQ n

def marks (n A : ℕ) := markList A (scoresQ n)

theorem basePrecision (n l : ℕ) (w : Letter n (2^l)) (s : ℚ) :
    ‖letterBase w s-embedQ (baseQ n l (raw w) s)‖≤timeStep n l := by
  rcases w with ⟨b,_|⟨u,v⟩⟩
  · exact heightRoutine n l s
  · exact trigAccuracy n l u.1 v.1 s

theorem letterAccurate (n l : ℕ) : letterPrecision letterQ n l := by
  intro w q
  have e := basePrecision n l w (if w.1 then -q else q)
  unfold readLetter letterQ
  have v : (raw w).1=w.1 := rfl
  rw [v]
  cases h : w.1 <;> simpa [h] using e

theorem scoresAccurate (n : ℕ) {A : ℕ} (p : 0<A) : accurate A (scoresQ n) :=
  programAccuracy p (Eventually.of_forall (letterAccurate n))

theorem decodedEndpoints {n A H : ℕ} {d : Decoder (n+1)} {tag : Fin (2^H)}
    {x : Ratios (n+1)} (hn : 2≤n) (hA : 0<A)
    (reader : readsList d H tag (marks n A))
    (g : ∀ i, 0≤x i ∧ x i<A) (r : restricted d x) :
    ∀ᶠ l in atTop, ∀ w : ProductCode n (2^l),
      earlyScore (decodeFactors w) (readLetter w.2) (startTime l) 1 x ≤ 2*threshold n l ∧
      ∀ t : ℝ, 1≤t → t≤1+2^⌈((n:ℝ)+1/10)*l⌉₊ →
        ‖deviation (decodeFactors w) (readLetter w.2) 1 t x‖ ≤ 3*threshold n l :=
  enumeratedEndpoints hn hA (scoresAccurate n hA) reader g r

#print axioms basePrecision
#print axioms letterAccurate
#print axioms scoresAccurate
#print axioms decodedEndpoints
end BoxCount
