import IntegerPowers

open MeasureTheory Filter Finset
namespace BoxCount

abbrev RawLetter := Bool × Option (ℤ × ℤ)
abbrev ModeQ (b : ℕ) := Set.Icc (-(b:ℤ)) (b:ℤ)
abbrev LetterQ (b : ℕ) := Bool × Option (ModeQ b × ModeQ b)
abbrev WordQ (n b : ℕ) := (Fin (n+1) → LetterQ b) × LetterQ b
abbrev IndexQ (n b m : ℕ) := WordQ n b × Option (Fin (2^m+1))

def raw {b : ℕ} (w : LetterQ b) : RawLetter :=
  (w.1,w.2.map (fun p => (p.1.1,p.2.1)))

abbrev LetterRoutine := ℕ → ℕ → RawLetter → Lookup

def gridQ (n l : ℕ) (p : Fin (n+1) → ℤ) (i : Fin (n+1)) : ℚ :=
  (p i:ℚ)*stepQ n l

def entryQ (f : LetterRoutine) (n l b m : ℕ) (p : Fin (n+1) → ℤ) (i : IndexQ n b m) : ℚ :=
  let V := fun j => f n l (raw (i.1.1 j))
  let u := f n l (raw i.1.2)
  match i.2 with
  | none => shortQ V u (gridQ n l p) (stepQ n l) (firstQ l) (duration n l)
  | some j => longQ V u (gridQ n l p) (stepQ n l) (ticks n l) j.val

def scoreQAt (f : LetterRoutine) (n l b m : ℕ) (p : Fin (n+1) → ℤ) :=
  univ.sup' univ_nonempty (entryQ f n l b m p)

def evaluateQ (f : LetterRoutine) (n : ℕ) : Estimates n := fun l p =>
  scoreQAt f n l (modesQ n l) (maxDepth n l) p

theorem evaluationEq (f : LetterRoutine) (n l : ℕ) (p : Fin (n+1) → ℤ) :
    evaluateQ f n l p =
    univ.sup' univ_nonempty (entryQ f n l (freqLimit n (2^l)) (depthAt n l) p) := by
  unfold evaluateQ
  rw [modesEq,depthEq]
  rfl

theorem gridQreal (n l : ℕ) (p : Fin (n+1) → ℤ) :
    (fun i => (gridQ n l p i:ℝ)) = gridPoint (meshBlock (n+1)*l) p := by
  funext i
  rw [gridQ,Rat.cast_mul,Rat.cast_intCast,stepQcast,timeStep,gridPoint,mul_one_div]

theorem gridQsize {n l A : ℕ} {p : Fin (n+1) → ℤ}
    (h : inGrid A (meshBlock (n+1)*l) p) :
    ∀ i, |(gridQ n l p i:ℝ)|≤A := by
  intro i
  have w := congrFun (gridQreal n l p) i
  rw [w,gridPoint]
  have e : 0≤(p i:ℝ) := by exact_mod_cast (h i).1
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  exact_mod_cast (h i).2.le

#print axioms evaluationEq
#print axioms gridQreal
#print axioms gridQsize
end BoxCount
