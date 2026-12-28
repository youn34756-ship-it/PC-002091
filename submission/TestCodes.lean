import TailPowers

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def freqLimit (n : ℕ) (N : ℝ) := ⌊N^(3*smallExponent (n+2))⌋₊

abbrev ModeIndex (n : ℕ) (N : ℝ) :=
  Set.Icc (-(freqLimit n N:ℤ)) (freqLimit n N:ℤ)

abbrev Letter (n : ℕ) (N : ℝ) :=
  Bool × Option (ModeIndex n N × ModeIndex n N)

abbrev ProductCode (n : ℕ) (N : ℝ) :=
  (Fin (n+1) → Letter n N) × Letter n N

variable {n : ℕ} {N : ℝ}

def letterBase (w : Letter n N) : ℝ → ℂ :=
  match w.2 with
  | none => liftHeight N (smallExponent (n+2))
  | some p => trigTest N (radius N (smallExponent (n+2))) p.1 p.2

def readLetter (w : Letter n N) (t : ℝ) :=
  letterBase w (if w.1 then -t else t)

theorem letterValid (w : Letter n N) :
    testFunction N (smallExponent (n+2)) (readLetter w) := by
  have k : standardTest N (smallExponent (n+2)) (letterBase w) := by
    unfold letterBase
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨_,_,rfl⟩
  cases h : w.1
  · have e : readLetter w = letterBase w := by funext t;simp [readLetter,h]
    rw [e]
    exact Or.inl k
  · exact Or.inr ⟨_,k,by funext t;simp [readLetter,h]⟩

def decodeFactors (w : ProductCode n N) : Factors (n+1) :=
  fun i => readLetter (w.1 i)

theorem codeValid (w : ProductCode n N) :
    validProduct N (decodeFactors w) (readLetter w.2) :=
  ⟨fun i => letterValid (w.1 i),letterValid w.2⟩

theorem letterCard (n : ℕ) (N : ℝ) :
    Fintype.card (Letter n N) = 2*((2*freqLimit n N+1)^2+1) := by
  have e : Fintype.card (ModeIndex n N) = 2*freqLimit n N+1 := by
    rw [Fintype.card_Icc,Int.card_Icc]
    omega
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_option,Fintype.card_prod,e,sq]

theorem codeCard (n : ℕ) (h : 1≤N) :
    (Fintype.card (ProductCode n N):ℝ) ≤ 20^(n+2)*N^((3:ℝ)/500) := by
  have p : 0<N := by linarith
  have q : 0<smallExponent (n+2) := by unfold smallExponent;positivity
  let S := N^(3*smallExponent (n+2))
  have e : 1≤S := Real.one_le_rpow h (by positivity)
  have u : (freqLimit n N:ℝ)≤S := Nat.floor_le (by linarith)
  have v : (Fintype.card (Letter n N):ℝ) ≤ 20*S^2 := by
    rw [letterCard]
    push_cast
    have t := pow_le_pow_left₀ (by positivity) (show 2*(freqLimit n N:ℝ)+1≤3*S by linarith) 2
    nlinarith [show 1≤S^2 from one_le_pow₀ e]
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,←pow_succ,Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity) v (n+2)).trans
  have y : 3*smallExponent (n+2)*(↑(2:ℕ):ℝ)*(↑(n+2:ℕ):ℝ)=3/500 := by
    unfold smallExponent
    have j : 0<(↑(n+2:ℕ):ℝ) := by positivity
    field_simp
    norm_num
  unfold S
  rw [mul_pow,←Real.rpow_mul_natCast p.le,←Real.rpow_mul_natCast p.le,y]

#print axioms letterValid
#print axioms codeValid
#print axioms letterCard
#print axioms codeCard
end BoxCount
