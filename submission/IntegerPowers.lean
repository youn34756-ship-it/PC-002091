import BinaryRoot

open MeasureTheory Filter Finset
namespace BoxCount

theorem rootFloor {d : ℕ} (hd : d≠0) {y : ℝ} (hy : 0≤y) {a : ℚ}
    (q : y^d=(a:ℝ)) : Nat.nthRoot d ⌊a⌋₊ = ⌊y⌋₊ := by
  have h : 0≤a := by exact_mod_cast (show 0≤(a:ℝ) by rw [←q];positivity)
  apply le_antisymm
  · apply Nat.le_floor
    apply (pow_le_pow_iff_left₀ (by positivity) hy hd).mp
    rw [q,←Nat.cast_pow]
    have w : ((Nat.nthRoot d ⌊a⌋₊ ^d:ℕ):ℚ) ≤ a :=
      le_trans (by exact_mod_cast (Nat.pow_nthRoot_le_iff.mpr (Or.inl hd) :
        Nat.nthRoot d ⌊a⌋₊ ^d≤⌊a⌋₊)) (Nat.floor_le h)
    exact_mod_cast w
  · rw [Nat.le_nthRoot_iff hd]
    apply Nat.le_floor
    have w := pow_le_pow_left₀ (by positivity) (Nat.floor_le hy) d
    rw [q] at w
    exact_mod_cast w

def exponentDen (n : ℕ) := 1000*(n+2)
def modesQ (n l : ℕ) := binaryRoot (exponentDen n) (((2:ℕ)^l)^3)
def radiusQ (n l : ℕ) :=
  binaryRoot (exponentDen n) (((2:ℕ)^l)^(exponentDen n+1)-1)+1

theorem denPos (n : ℕ) : 0<exponentDen n := by unfold exponentDen;positivity

theorem exponentId (n : ℕ) : smallExponent (n+2)*(exponentDen n:ℝ)=1 := by
  unfold smallExponent exponentDen
  push_cast
  field_simp

theorem modesEq (n l : ℕ) : modesQ n l=freqLimit n (2^l) := by
  rw [modesQ,freqLimit,binaryExact (denPos n)]
  have h := rootFloor (denPos n).ne' (by positivity :
    0≤((2:ℝ)^l)^(3*smallExponent (n+2))) (a:=↑(((2:ℕ)^l)^3)) (by
      rw [←Real.rpow_mul_natCast (by positivity),mul_assoc,exponentId,mul_one]
      push_cast
      norm_cast)
  simpa only [Nat.floor_natCast] using h

theorem radiusEq (n l : ℕ) : radiusQ n l=radius (2^l) (smallExponent (n+2)) := by
  let d := exponentDen n
  let m := ((2:ℕ)^l)^(d+1)
  let y := (2:ℝ)^l*((2:ℝ)^l)^smallExponent (n+2)
  have p : 0<y := by unfold y;positivity
  have u : y^d=(m:ℝ) := by
    unfold y m d
    rw [mul_pow,←Real.rpow_mul_natCast (by positivity),exponentId,Real.rpow_one,pow_succ]
    push_cast
    rfl
  let r := Nat.nthRoot d (m-1)
  have h : 0<m := by unfold m;positivity
  have v : (r:ℝ)^d < y^d := by
    rw [u]
    exact_mod_cast (show r^d<m from lt_of_le_of_lt
      (Nat.pow_nthRoot_le_iff.mpr (Or.inl (denPos n).ne')) (by omega))
  have w : y^d≤((r:ℝ)+1)^d := by
    rw [u]
    exact_mod_cast (show m≤(r+1)^d by
      have e : m-1<(r+1)^d := Nat.lt_pow_nthRoot_add_one (denPos n).ne' _
      omega)
  rw [radiusQ,binaryExact (denPos n)]
  change r+1=⌈y⌉₊
  symm
  rw [Nat.ceil_eq_iff (by omega),Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  exact ⟨lt_of_not_ge (fun e => v.not_ge (pow_le_pow_left₀ p.le e _)),
    (pow_le_pow_iff_left₀ p.le (by positivity) (denPos n).ne').mp w⟩

#print axioms rootFloor
#print axioms denPos
#print axioms exponentId
#print axioms modesEq
#print axioms radiusEq
end BoxCount
