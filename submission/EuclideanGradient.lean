import RootDerivative

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ}

def vecAxis (i : Fin n) (b : Bool) : Space n :=
  fun j => if j=i then (if b then (0,1) else (1,0)) else 0

def gradSq (y : Ratios n) (x : Space n) :=
  ∑ i, ∑ b : Bool, (fderiv ℝ (boxQ y).value x (vecAxis i b))^2

def gradientSize (y : Ratios n) (x : Space n) := Real.sqrt (gradSq y x)

theorem phasePartial (y : Ratios n) (x : Space n) (i : Fin n) (b : Bool) :
    (boxQ y).diff x (vecAxis i b) =
      if b then -(2*y i*(x i).2) else 2*y i*(x i).1 := by
  rw [show (boxQ y).diff = ∑ j, y j • (squareSlope (firstCoord j)-squareSlope (secondCoord j))
    from rfl, _root_.sum_apply, _root_.sum_apply, sum_eq_single i]
  · cases b <;> simp [squareSlope,firstCoord,secondCoord,vecAxis] <;> ring
  · intro j _ h
    simp [squareSlope,firstCoord,secondCoord,vecAxis,h]
  simp

theorem gradientFormula (y : Ratios n) (x : Space n) :
    gradSq y x=∑ i, 4*y i^2*((x i).1^2+(x i).2^2) := by
  rw [gradSq,((boxQ y).correct x).fderiv]
  apply sum_congr rfl
  intro i _
  simp [phasePartial];ring

theorem rotatedGradient (y : Ratios (n+2)) (b : Bool) (z : Chart n) (v : ℝ) :
    gradSq y (place b z v) = 4*(pivotY y b)^2*(z.1.1^2+v^2) +
      4*(pivotY y (!b))^2*(z.2^2+z.1.2.1^2) + gradSq (tailY y) z.1.2.2 := by
  rw [gradientFormula,gradientFormula,Fin.sum_univ_succ,Fin.sum_univ_succ]
  cases b <;> simp only [place,together,exchange,Fin.cons_zero,Fin.cons_succ,pivotY,tailY,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,rotateNorm] <;> ring

#print axioms phasePartial
#print axioms gradientFormula
#print axioms rotatedGradient
end BoxCount
