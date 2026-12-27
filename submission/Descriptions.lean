import BoxImports

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def block (D : ℕ) := 1000*(D+1)

def bitBudget (D k : ℕ) := ((D*block D-1)*k)/block D

abbrev Programs (D k : ℕ) := Σ n : Fin (bitBudget D k + 1), Fin (2^n.val)

theorem cardPrograms (D k : ℕ) :
    Fintype.card (Programs D k) = 2^(bitBudget D k + 1)-1 := by
  simp only [Programs,Fintype.card_sigma,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => 2^i), Nat.geomSum_eq (by decide : 2≤2)]
  simp

def decayRate (D : ℕ) : ℝ := 2 ^ (-(1:ℝ)/(block D:ℝ))

theorem budget_div {D : ℕ} (hD : 0<D) (k : ℕ) :
    (bitBudget D k:ℝ) ≤ (D:ℝ)*k-(k:ℝ)/(block D:ℝ) := by
  have a : 0<block D := by unfold block;omega
  have b : 1≤D*block D := Nat.mul_pos hD a
  have t : bitBudget D k * block D ≤ (D*block D-1)*k := Nat.div_mul_le_self _ _
  have u : (bitBudget D k:ℝ)*block D ≤ ((D:ℝ)*block D-1)*k := by
    have e := Nat.cast_le (α:=ℝ) |>.mpr t
    push_cast [Nat.cast_sub b] at e
    exact e
  have p : (0:ℝ)<block D := by exact_mod_cast a
  rw [le_sub_comm, div_le_iff₀ p]
  linarith

theorem geometric_cost {D : ℕ} (hD : 0<D) (k : ℕ) :
    (Fintype.card (Programs D k):ℝ)*(2/(2:ℝ)^k)^D ≤
    2^(D+1)*decayRate D^k := by
  have hc : (Fintype.card (Programs D k):ℝ) ≤ (2:ℝ)^(bitBudget D k+1) := by
    exact_mod_cast (show Fintype.card (Programs D k) ≤ 2^(bitBudget D k+1) by
      rw [cardPrograms];exact Nat.sub_le _ _)
  refine le_trans (mul_le_mul_of_nonneg_right hc (by positivity : 0≤(2/(2:ℝ)^k)^D)) ?_
  rw [div_pow,←pow_mul,←mul_div_assoc,div_le_iff₀] <;> try positivity
  unfold decayRate
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  simp only [←Real.rpow_natCast,←Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have g := budget_div hD k
  linarith [show -(1:ℝ)/(block D:ℝ)*k= -((k:ℝ)/block D) by ring]

#print axioms cardPrograms
#print axioms budget_div
#print axioms geometric_cost
end BoxCount
