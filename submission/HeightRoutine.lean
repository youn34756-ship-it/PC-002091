import RationalLattice

open MeasureTheory Filter Finset
namespace BoxCount

def heightQ (n l : ℕ) (s : ℚ) : ℚ :=
  let d := exponentDen n
  let h := stepQ n l
  h * binaryRoot (2*d) ⌊(maxSquaredQ (2^l) s)^(d+1) / h^(2*d)⌋₊

theorem heightPower (n l : ℕ) (s : ℚ) :
    (heightTest (2^l) (1+smallExponent (n+2)) s / (stepQ n l:ℝ))^(2*exponentDen n) =
    ((maxSquaredQ (2^l) s ^ (exponentDen n+1) / stepQ n l ^ (2*exponentDen n):ℚ):ℝ) := by
  rw [div_pow,Rat.cast_div,Rat.cast_pow,Rat.cast_pow,maxSquaredCast,Nat.cast_pow,Nat.cast_ofNat]
  have p := (unitBounds (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=l)) s).1
  rw [heightTest,←Real.rpow_mul_natCast p.le,←pow_mul,←Real.rpow_natCast (latticeMax _ _)
    (2*(exponentDen n+1))]
  congr 2
  push_cast
  linarith only [exponentId n]

theorem heightAccuracy (n l : ℕ) (s : ℚ) :
    |heightTest (2^l) (1+smallExponent (n+2)) s-(heightQ n l s:ℝ)|≤timeStep n l := by
  let y := heightTest (2^l) (1+smallExponent (n+2)) s
  have p : 0<y := Real.rpow_pos_of_pos (unitBounds (one_le_pow₀
    (by norm_num : (1:ℝ)≤2)) s).1 _
  have h : 0<(stepQ n l:ℝ) := by exact_mod_cast stepQpos n l
  have w := rootFloor (show 2*exponentDen n ≠ 0 by have := denPos n;positivity)
    (div_nonneg p.le h.le) (heightPower n l s)
  rw [heightQ,binaryExact (by have := denPos n; positivity),w,Rat.cast_mul,Rat.cast_natCast,←stepQcast]
  have v := (le_div_iff₀ h).mp (Nat.floor_le (div_nonneg p.le h.le))
  have u := (div_lt_iff₀ h).mp (Nat.lt_floor_add_one (y/(stepQ n l:ℝ)))
  change |y - (stepQ n l:ℝ)*⌊y/(stepQ n l:ℝ)⌋₊| ≤ _
  rw [abs_le]
  constructor <;> linarith

theorem heightRoutine (n l : ℕ) (s : ℚ) :
    ‖liftHeight (2^l) (smallExponent (n+2)) s - embedQ (heightQ n l s,0)‖≤timeStep n l := by
  have u : embedQ (heightQ n l s,0) = ((heightQ n l s:ℝ):ℂ) := by
    apply Complex.ext <;> simp [embedQ]
  rw [u,liftHeight,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact heightAccuracy _ _ _

#print axioms heightPower
#print axioms heightAccuracy
#print axioms heightRoutine
end BoxCount
