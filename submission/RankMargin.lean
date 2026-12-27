import DyadicCodes

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def meshBlock (D : ℕ) := 100*(D+1)

theorem bitLoss {D : ℕ} (hD : 0<D) (l : ℕ) :
    let k := meshBlock D*l
    10*(D*k) < 10*bitBudget D k + 10 + l := by
  let B := meshBlock D
  let k := B*l
  have b : 0<B := by unfold B meshBlock;omega
  have p : 0<block D := by unfold block;omega
  have q : 1≤D*block D := Nat.mul_pos hD p
  have e : (D*block D-1)*k+k=D*k*block D := by
    rw [←Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel q]
    ring
  have u : (D*block D-1)*k < (bitBudget D k + 1)*block D := by
    unfold bitBudget
    rw [Nat.succ_mul,mul_comm (_ / _)]
    have := Nat.mod_add_div ((D*block D-1)*k) (block D)
    have := Nat.mod_lt ((D*block D-1)*k) p
    omega
  have m : block D=10*B := by unfold block B meshBlock;ring
  have v : D*k*block D < (bitBudget D k + 1)*block D+k := by omega
  apply Nat.lt_of_mul_lt_mul_right (a:=B)
  change 10*(D*k)*B < (10*bitBudget D k + 10 + l)*B
  rw [m] at v
  change D*k*(10*B)<(bitBudget D k+1)*(10*B)+B*l at v
  nlinarith only [v]

theorem rankCapacity {D : ℕ} (hD : 0<D) (C H l n : ℕ)
    (hl : 10*(C+H+2) ≤ l)
    (count : n*2^(l/2) ≤ 2^(D*(meshBlock D*l)+C)) :
    let k := meshBlock D*l
    H≤bitBudget D k ∧ n≤2^(bitBudget D k-H) := by
  let k := meshBlock D*l
  have z := bitLoss hD l
  have p : 1≤D*meshBlock D := Nat.mul_pos hD (by unfold meshBlock;omega)
  have e : l≤D*k := by unfold k;rw [←Nat.mul_assoc];exact Nat.le_mul_of_pos_left _ p
  have i : 10*(D*k) < 10*bitBudget D k + 10 + l := z
  refine ⟨by change H≤bitBudget D k;omega,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0<2^(l/2) by positivity)
  rw [←pow_add]
  apply count.trans
  exact Nat.pow_le_pow_right (by decide) (by change D*k+C≤bitBudget D k-H+l/2;omega)

#print axioms bitLoss
#print axioms rankCapacity
end BoxCount
