import FiberLimit

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

abbrev Duo := ℝ × ℝ

def diagCos := Real.sqrt (1/2)

theorem diagSquare : diagCos^2=1/2 := Real.sq_sqrt (by norm_num)

theorem diagPos : 0<diagCos := by unfold diagCos;positivity

def rotatePair (p : Duo) : Duo :=
  (diagCos*(p.1+p.2),diagCos*(p.2-p.1))

def diffCoord (p : Duo) := diagCos*(p.1-p.2)

def sumCoord (p : Duo) := diagCos*(p.1+p.2)

theorem rotateInverse (p : Duo) :
    diffCoord (rotatePair p)=p.1 ∧ sumCoord (rotatePair p)=p.2 ∧
    rotatePair (diffCoord p,sumCoord p)=p := by
  simp only [diffCoord,sumCoord,rotatePair]
  refine ⟨?_,?_,Prod.ext ?_ ?_⟩
  all_goals try dsimp only
  all_goals first | linear_combination 2*p.1*diagSquare | linear_combination 2*p.2*diagSquare

theorem rotateNorm (p : Duo) :
    (rotatePair p).1^2+(rotatePair p).2^2=p.1^2+p.2^2 := by
  unfold rotatePair;dsimp only
  linear_combination 2*(p.1^2+p.2^2)*diagSquare

theorem rotateForm (p : Duo) : (rotatePair p).1^2-(rotatePair p).2^2=2*p.1*p.2 := by
  unfold rotatePair;dsimp only
  linear_combination 4*p.1*p.2*diagSquare

theorem shearPreserving (a : ℝ) : MeasurePreserving (fun z : Duo => (z.1,z.2+a*z.1)) := by
  apply (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g:=fun x y : ℝ => y+a*x) (by unfold Function.uncurry;fun_prop)
  filter_upwards with x
  exact (measurePreserving_add_right volume (a*x)).map_eq

theorem rotatePreserving : MeasurePreserving rotatePair := by
  have x : MeasurePreserving (Prod.swap : Duo → Duo) := Measure.measurePreserving_swap
  let a := 2*diagCos-1
  have y := x.comp ((shearPreserving a).comp x)
  apply (y.comp ((shearPreserving (-diagCos)).comp y)).congr
    (show Measurable rotatePair by unfold rotatePair;fun_prop)
  filter_upwards with z
  simp only [Function.comp_apply,Prod.swap,rotatePair,Prod.mk.injEq,a]
  constructor
  · linear_combination (-2*z.1+(4-4*diagCos)*z.2)*diagSquare
  · linear_combination -2*z.2*diagSquare

#print axioms diagSquare
#print axioms diagPos
#print axioms rotateInverse
#print axioms rotateNorm
#print axioms rotateForm
#print axioms shearPreserving
#print axioms rotatePreserving
end BoxCount
