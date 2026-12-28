import AllEndpoints

open MeasureTheory Filter Finset
namespace BoxCount

def thresholdInt (n l : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (((2:ℕ)^l)^(4*n-1)-1))+1

theorem fourthRootCeil {a : ℕ} {b : ℝ} (h : b^4=a) (p : 0<b) :
    ⌈b⌉ = ((Nat.sqrt (Nat.sqrt (a-1))+1:ℕ):ℤ) := by
  let r := Nat.sqrt (Nat.sqrt (a-1))
  have j : r^4 ≤ a-1 := by
    rw [show 4=2*2 by decide,pow_mul,sq,sq]
    exact Nat.le_sqrt.mp (Nat.le_sqrt.mp (le_refl r))
  have t : a-1 < (r+1)^4 := by
    rw [show 4=2*2 by decide,pow_mul,sq,sq]
    exact Nat.sqrt_lt.mp (Nat.sqrt_lt.mp (Nat.lt_succ_self r))
  have ha : 0<a := by exact_mod_cast (show (0:ℝ)<a from h ▸ pow_pos p _)
  have u : (r:ℝ)^4<b^4 := by rw [h];exact_mod_cast (show r^4<a by omega)
  have v : b^4≤((r:ℝ)+1)^4 := by rw [h];exact_mod_cast (show a≤(r+1)^4 by omega)
  rw [Int.ceil_eq_iff]
  change ((↑(↑(r+1:ℕ):ℤ):ℝ)-1<b ∧ b≤(↑(↑(r+1:ℕ):ℤ):ℝ))
  push_cast
  rw [add_sub_cancel_right]
  constructor
  · exact lt_of_not_ge (fun e => u.not_ge (pow_le_pow_left₀ p.le e _))
  · exact le_of_not_gt (fun e => v.not_gt (pow_lt_pow_left₀ e (by positivity) (by decide)))

theorem thresholdExact {n : ℕ} (hn : 2≤n) (l : ℕ) :
    ⌈threshold n l⌉=(thresholdInt n l:ℤ) := by
  unfold thresholdInt threshold scoreLevel
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  apply fourthRootCeil _ (by positivity)
  rw [←Real.rpow_mul_natCast (by positivity),Nat.cast_pow,Nat.cast_pow, Nat.cast_ofNat,Nat.cast_ofNat,
    ←Real.rpow_natCast ((2:ℝ)^l) (4*n-1)]
  congr 1
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

#print axioms fourthRootCeil
#print axioms thresholdExact
end BoxCount
