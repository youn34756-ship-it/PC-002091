import Height
import HarmonicCost

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def rowLen (N s : ℝ) (q p : ℤ) :=
  Real.sqrt (((q:ℝ)/N)^2 + (N*((q:ℝ)*s-p))^2)

def rowInv (N s : ℝ) (q p : ℤ) := (rowLen N s q p)⁻¹

def candidate (N s : ℝ) (q : ℕ) :=
  if q=0 then (1:ℝ)/N else rowInv N s q (round (q*s))

def choices (N : ℝ) := range (⌊N^2⌋₊+1)

theorem baseChoice (N : ℝ) : 0 ∈ choices N := mem_range.mpr (by omega)

def latticeMax (N s : ℝ) :=
  (choices N).sup' ⟨0,baseChoice N⟩ (candidate N s)

theorem maxChosen (N s : ℝ) :
    ∃ q ∈ choices N, latticeMax N s=candidate N s q :=
  exists_mem_eq_sup' _ _

theorem baseHeight (N s : ℝ) : 1/N≤latticeMax N s := by
  have t := le_sup' (candidate N s) (baseChoice N)
  rw [candidate,ite_eq_left rfl] at t
  exact t

theorem rowLen_sq (N s : ℝ) (q p : ℤ) :
    rowLen N s q p ^ 2 = ((q:ℝ)/N)^2 + (N*((q:ℝ)*s-p))^2 :=
  Real.sq_sqrt (by positivity)

theorem rowLen_lower {N : ℝ} (h : 0<N) (s : ℝ) (q p : ℤ) :
    |(q:ℝ)|/N ≤ rowLen N s q p ∧ |N*((q:ℝ)*s-p)|≤rowLen N s q p := by
  unfold rowLen
  constructor
  · rw [show |(q:ℝ)| / N = |(q:ℝ)/N| by rw [abs_div,abs_of_pos h],Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
    apply le_add_of_nonneg_right;positivity
  · rw [Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
    apply le_add_of_nonneg_left;positivity

theorem rowLen_base {N : ℝ} (h : 0<N) (s : ℝ) (p : ℤ) :
    rowLen N s 0 p=N*|(p:ℝ)| := by
  simp [rowLen,Real.sqrt_sq_eq_abs,abs_mul,abs_of_pos h]

theorem rowLen_pos {N : ℝ} (h : 0<N) (s : ℝ) {q p : ℤ} (nz : q≠0 ∨ p≠0) :
    0<rowLen N s q p := by
  by_cases e : q=0
  · have hp : (p:ℝ)≠0 := by exact_mod_cast (nz.resolve_left (not_not.mpr e))
    rw [e,rowLen_base h];positivity
  · have hq : (q:ℝ)≠0 := by exact_mod_cast e
    exact lt_of_lt_of_le (by positivity) (rowLen_lower h s q p).1

theorem shortRow {N : ℝ} (h : 0<N) (s : ℝ) {q : ℤ} (hq : q≠0) (p : ℤ) :
    rowInv N s q p ≤ rowInv N s q (round (q*s)) := by
  have t := round_le ((q:ℝ)*s) p
  unfold rowInv
  rw [←one_div,←one_div]
  apply one_div_le_one_div_of_le (rowLen_pos h s (.inl hq))
  apply Real.sqrt_le_sqrt
  apply add_le_add le_rfl
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr t) (sq_nonneg N)

#print axioms baseChoice
#print axioms maxChosen
#print axioms baseHeight
#print axioms rowLen_sq
#print axioms rowLen_lower
#print axioms rowLen_base
#print axioms rowLen_pos
#print axioms shortRow
end BoxCount
