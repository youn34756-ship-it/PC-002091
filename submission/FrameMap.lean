import AreaIntegral

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ}

def frame (n : ℕ) (b : Bool) : (Chart n × ℝ) →L[ℝ] Space (n+2) :=
  LinearMap.toContinuousLinearMap
    { toFun := Function.uncurry (place b)
      map_add' := by
        intro z w
        funext i
        cases i using Fin.cases with
        | zero =>
          cases b <;> apply Prod.ext <;> simp [Function.uncurry,place,together,exchange,rotatePair] <;> ring
        | succ i =>
          cases i using Fin.cases with
          | zero =>
            cases b <;> apply Prod.ext <;> simp [Function.uncurry,place,together,exchange,rotatePair] <;> ring
          | succ i => rfl
      map_smul' := by
        intro a z
        funext i
        cases i using Fin.cases with
        | zero =>
          cases b <;> apply Prod.ext <;> simp [Function.uncurry,place,together,exchange,rotatePair] <;> ring
        | succ i =>
          cases i using Fin.cases with
          | zero =>
            cases b <;> apply Prod.ext <;> simp [Function.uncurry,place,together,exchange,rotatePair] <;> ring
          | succ i => rfl }

def euclideanPair (x y : Duo) := x.1*y.1+x.2*y.2
def spaceDot (x y : Space n) := ∑ i, euclideanPair (x i) (y i)
def chartDot (x y : Chart n) :=
  x.1.1*y.1.1+x.1.2.1*y.1.2.1+x.2*y.2 + spaceDot x.1.2.2 y.1.2.2

theorem rotationDot (x y : Duo) :
    euclideanPair (rotatePair x) (rotatePair y) = euclideanPair x y := by
  simp only [euclideanPair,rotatePair]
  linear_combination 2*(x.1*y.1+x.2*y.2)*diagSquare

theorem frameDot (b : Bool) (z w : Chart n × ℝ) :
    spaceDot (frame n b z) (frame n b w)=chartDot z.1 w.1 + z.2*w.2 := by
  change spaceDot (place b z.1 z.2) (place b w.1 w.2)=_
  rw [spaceDot,Fin.sum_univ_succ,Fin.sum_univ_succ]
  cases b <;> simp only [place,together,exchange,Fin.cons_zero,Fin.cons_succ,
    Bool.false_eq_true,ite_false,ite_true,rotationDot,chartDot,spaceDot] <;>
    simp only [euclideanPair] <;> ring

#print axioms rotationDot
#print axioms frameDot
end BoxCount
