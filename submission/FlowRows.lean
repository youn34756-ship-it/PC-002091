import ArithmeticRanks

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def physicalLength (x M ξ : ℝ) (q p : ℤ) :=
  Real.sqrt (((q:ℝ)*Real.sqrt x/M)^2+(((q:ℝ)*Real.sqrt x*ξ-p/Real.sqrt x)*M)^2)

def rowHeight (x M ξ : ℝ) := latticeMax (M/Real.sqrt x) (x*ξ)

variable {x M N : ℝ}

theorem actualLength (hx : 0<x) (hm : 0<M) (ξ : ℝ) (q p : ℤ) :
    physicalLength x M ξ q p = rowLen (M/Real.sqrt x) (x*ξ) q p := by
  rw [physicalLength,rowIdentity _ _ _ _ _ (Real.sqrt_pos.mpr hx),Real.sq_sqrt hx.le,rowLen]
  have e : Real.sqrt x*(q/M)=(q:ℝ)/(M/Real.sqrt x) := by field_simp
  rw [e]

theorem actualShortest (hx : 0<x) (hm : 0<M) (ξ : ℝ) :
    ∃ q p : ℤ, (q≠0 ∨ p≠0) ∧ rowHeight x M ξ=(physicalLength x M ξ q p)⁻¹ ∧
      ∀ r u : ℤ, r≠0 ∨ u≠0 → physicalLength x M ξ q p ≤ physicalLength x M ξ r u := by
  simp only [actualLength hx hm,rowHeight]
  exact shortestRow (by positivity) _

theorem maxPositive (h : 0<N) (s : ℝ) : 0<latticeMax N s :=
  lt_of_lt_of_le (by positivity) (baseHeight _ _)

theorem maxEven (h : 0<N) (s : ℝ) : latticeMax N (-s) = latticeMax N s := by
  have e (t : ℝ) : latticeMax N (-t) ≤ latticeMax N t := by
    obtain ⟨q,p,w,r⟩ := realizes h (-t)
    rw [r]
    apply le_trans _ (latticeUpper h t (show (q:ℤ)≠0 ∨ -p≠0 by omega))
    have j : N*((q:ℤ)*(-t)-p) = -(N*((q:ℤ)*t-(-p:ℤ))) := by push_cast;ring
    rw [rowInv,rowInv,rowLen,rowLen,j,neg_sq]
  exact le_antisymm (e s) (by simpa using e (-s))

def rowCost (x : ℝ) := 2/Real.sqrt x + Real.sqrt x

theorem rowCompare (hx : 0<x) (h : 0<N) (lo : N≤M) (hi : M≤2*N) (s : ℝ) :
    latticeMax (M/Real.sqrt x) s ≤ rowCost x*latticeMax N s := by
  have a : 0<Real.sqrt x := by positivity
  have m := h.trans_le lo
  have c : 0<rowCost x := by unfold rowCost;positivity
  let P := M/Real.sqrt x
  have p : 0<P := by unfold P;positivity
  obtain ⟨q,r,nz,e,_⟩ := shortestRow p s
  have d : P/N≤rowCost x := by
    unfold P rowCost
    rw [div_right_comm]
    exact le_trans (div_le_div_of_nonneg_right ((div_le_iff₀ h).mpr hi) a.le) (by linarith)
  have u : N/P≤rowCost x := by
    unfold P rowCost
    rw [div_div_eq_mul_div]
    apply le_trans _ (le_add_of_nonneg_left (by positivity : 0≤2/Real.sqrt x))
    exact (div_le_iff₀ m).mpr (by nlinarith)
  have b : rowLen N s q r ≤ rowCost x * rowLen P s q r := by
    apply le_of_sq_le_sq _ (mul_nonneg c.le (rowLen_pos p s nz).le)
    rw [rowLen_sq,mul_pow (rowCost x),rowLen_sq,mul_add]
    have t : (q:ℝ)/N=P/N*(q/P) := by field_simp
    have z : N*((q:ℝ)*s-r)=N/P*(P*((q:ℝ)*s-r)) := by field_simp
    rw [t,z]
    simp only [mul_pow]
    exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) d _)
      (sq_nonneg _)) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) u _)
      (by positivity))
  rw [e]
  apply le_trans _ (mul_le_mul_of_nonneg_left (latticeUpper h s nz) c.le)
  rw [rowInv,←one_div,←div_eq_mul_inv,div_le_div_iff₀ (rowLen_pos p s nz) (rowLen_pos h s nz),
    one_mul]
  exact b

#print axioms actualLength
#print axioms actualShortest
#print axioms maxPositive
#print axioms maxEven
#print axioms rowCompare
end BoxCount
