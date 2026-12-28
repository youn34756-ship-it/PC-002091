import RationalGrid
import RootImports

open MeasureTheory Filter Finset
namespace BoxCount

def rootDigits (d a : ℕ) : ℕ → ℕ → ℕ
  | 0,lo => lo
  | k+1,lo =>
    let mid := lo+2^k
    rootDigits d a k (if mid^d≤a then mid else lo)

def binaryRoot (d a : ℕ) := rootDigits d a (a.log2/d+1) 0

theorem digitsExact {d : ℕ} (hd : 0<d) (a k lo : ℕ)
    (u : lo≤Nat.nthRoot d a) (v : Nat.nthRoot d a<lo+2^k) :
    rootDigits d a k lo = Nat.nthRoot d a := by
  induction k generalizing lo with
  | zero => rw [rootDigits];simp only [pow_zero] at v;omega
  | succ k ih =>
    rw [rootDigits]
    rw [pow_succ] at v
    by_cases p : (lo+2^k)^d≤a
    · rw [ite_eq_left p]
      exact ih _ ((Nat.le_nthRoot_iff hd.ne').mpr p) (by omega)
    · rw [ite_eq_right p]
      exact ih _ u (lt_of_not_ge (mt (Nat.le_nthRoot_iff hd.ne').mp p))

theorem binaryExact {d : ℕ} (hd : 0<d) (a : ℕ) :
    binaryRoot d a=Nat.nthRoot d a := by
  apply digitsExact hd _ _ _ (Nat.zero_le _)
  rw [zero_add,Nat.nthRoot_lt_iff hd.ne',←pow_mul]
  apply lt_of_lt_of_le Nat.lt_log2_self
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_comm]
  exact Nat.lt_mul_div_succ _ hd

#print axioms digitsExact
#print axioms binaryExact
end BoxCount
