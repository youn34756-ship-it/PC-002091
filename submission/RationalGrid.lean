import ScoreErrors

open MeasureTheory Filter Finset
namespace BoxCount

def gridBits (n l : ℕ) := 100*(n+2)*l
def ticks (n l : ℕ) := 2^gridBits n l
def stepQ (n l : ℕ) : ℚ := 1/(ticks n l:ℚ)
def startBits (l : ℕ) := ⌈(11:ℚ)/10*l⌉₊
def firstQ (l : ℕ) : ℚ := 1/2^startBits l
def duration (n l : ℕ) := ticks n l - 2^(gridBits n l-startBits l)
def maxDepth (n l : ℕ) := ⌈((n:ℚ)+1/10)*l⌉₊+gridBits n l

theorem ceilQ (x : ℚ) : ⌈x⌉₊=⌈(x:ℝ)⌉₊ := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    exact_mod_cast Nat.le_ceil (x:ℝ)
  · rw [Nat.ceil_le]
    exact_mod_cast Nat.le_ceil x

theorem startQcast (l : ℕ) : (firstQ l:ℝ)=startTime l := by
  rw [firstQ,startTime,startBits,ceilQ]
  push_cast
  rfl

theorem depthEq (n l : ℕ) : maxDepth n l=depthAt n l := by
  rw [maxDepth,depthAt,ceilQ]
  push_cast
  rfl

theorem stepQcast (n l : ℕ) : (stepQ n l:ℝ)=timeStep n l := by
  rw [stepQ,ticks,timeStep]
  push_cast
  rfl

theorem stepQpos (n l : ℕ) : 0<stepQ n l := by unfold stepQ ticks;positivity

theorem tickSpan (n l : ℕ) : (ticks n l:ℝ)*stepQ n l=1 := by
  unfold stepQ ticks
  push_cast
  field_simp

theorem durationEq (n l : ℕ) :
    (firstQ l:ℝ)+(duration n l:ℝ)*stepQ n l=1 := by
  have u : startBits l≤gridBits n l := by
    rw [startBits,Nat.ceil_le,gridBits]
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℚ) l,Nat.cast_nonneg (α:=ℚ) n]
  have e : 2^(gridBits n l-startBits l)≤ticks n l :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  rw [duration,Nat.cast_sub e,sub_mul,tickSpan,firstQ,stepQ,ticks]
  push_cast
  have v : (2:ℝ)^gridBits n l=2^(gridBits n l-startBits l)*2^startBits l := by
    rw [←pow_add,Nat.sub_add_cancel u]
  rw [v]
  field_simp
  ring

#print axioms ceilQ
#print axioms startQcast
#print axioms depthEq
#print axioms stepQcast
#print axioms stepQpos
#print axioms tickSpan
#print axioms durationEq
end BoxCount
