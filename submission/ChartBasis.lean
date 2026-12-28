import FrameMap

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ}

theorem tailDot (i j : Fin n) (a b : Bool) :
    spaceDot (vecAxis i a) (vecAxis j b) = if (i,a)=(j,b) then 1 else 0 := by
  rw [spaceDot,sum_eq_single i]
  · cases a <;> cases b <;> by_cases t : i=j <;>
      simp [vecAxis,euclideanPair,t]
  · intro k _ t
    simp [vecAxis,t,euclideanPair]
  simp

theorem chartOrthonormal (i j : Directions n) :
    chartDot (baseAxis i) (baseAxis j) = if i=j then 1 else 0 := by
  rcases i with i|⟨i,a⟩ <;> rcases j with j|⟨j,b⟩
  · fin_cases i <;> fin_cases j <;> norm_num [baseAxis,chartDot,spaceDot,euclideanPair]
  · fin_cases i <;> norm_num [baseAxis,chartDot,spaceDot,euclideanPair]
  · fin_cases j <;> norm_num [baseAxis,chartDot,spaceDot,euclideanPair]
  simp [baseAxis,chartDot,tailDot]

#print axioms tailDot
#print axioms chartOrthonormal
end BoxCount
