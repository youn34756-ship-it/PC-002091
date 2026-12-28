import ArithmeticDimension

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

open Matrix

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

def basePoint (x : ℝ) : Mat2 := !![Real.sqrt x,0;0,(Real.sqrt x)⁻¹]
def horocycle (ξ : ℝ) : Mat2 := !![1,ξ;0,1]
def geodesic (t : ℝ) : Mat2 := !![Real.exp (-t),0;0,Real.exp t]
def orbit (x M ξ : ℝ) := basePoint x * horocycle ξ * geodesic (Real.log M)

def rowNorm (g : Mat2) (u : Fin 2 → ℤ) :=
  let w := vecMul (fun i => (u i:ℝ)) g
  Real.sqrt (w 0^2+w 1^2)

theorem orbitDet {x : ℝ} (p : 0<x) (M ξ : ℝ) : (orbit x M ξ).det=1 := by
  have a := (Real.sqrt_pos.mpr p).ne'
  simp [orbit,det_fin_two,basePoint,horocycle,geodesic,Real.exp_neg]
  field_simp

theorem orbitLength (x ξ : ℝ) {M : ℝ} (h : 0<M) (u : Fin 2 → ℤ) :
    rowNorm (orbit x M ξ) u = physicalLength x M ξ (u 0) (-(u 1)) := by
  simp [rowNorm,orbit,basePoint,horocycle,geodesic,vecMul_apply,dotProduct,
    Fin.sum_univ_two,Real.exp_neg,Real.exp_log h,physicalLength]
  congr 1
  ring

def minimumSpec (x M ξ : ℝ) :=
  (orbit x M ξ).det=1 ∧ ∃ u : Fin 2 → ℤ, u≠0 ∧ 0<rowNorm (orbit x M ξ) u ∧
    rowHeight x M ξ=(rowNorm (orbit x M ξ) u)⁻¹ ∧
    ∀ v : Fin 2 → ℤ, v≠0 → rowNorm (orbit x M ξ) u ≤ rowNorm (orbit x M ξ) v

theorem rowMinimum {x M : ℝ} (p : 0<x) (h : 0<M) (ξ : ℝ) : minimumSpec x M ξ := by
  obtain ⟨q,r,u,v,w⟩ := actualShortest p h ξ
  refine ⟨orbitDet p _ _,![q,-r],?_,?_⟩
  · intro e
    have a := congrFun e 0
    have b := congrFun e 1
    simp at a b;omega
  rw [orbitLength x ξ h]
  simp only [cons_val_zero,cons_val_one,neg_neg]
  refine ⟨?_,v,?_⟩
  · rw [actualLength p h]
    exact rowLen_pos (by positivity) _ u
  intro t ht
  rw [orbitLength x ξ h]
  apply w
  by_contra! e
  apply ht
  funext i
  fin_cases i <;> simp [e.1,neg_eq_zero.mp e.2]

#print axioms orbitDet
#print axioms orbitLength
#print axioms rowMinimum
end BoxCount
