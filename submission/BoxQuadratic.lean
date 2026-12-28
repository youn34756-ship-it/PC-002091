import CoordinateTilings

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d : ℕ}

def firstCoord (i : Fin d) : Space d →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj i)

def secondCoord (i : Fin d) : Space d →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj i)

def squareSlope (f : Space d →L[ℝ] ℝ) : Space d →L[ℝ] Space d →L[ℝ] ℝ :=
  f.smulRight f + f.smulRight f

theorem squareD (f : Space d →L[ℝ] ℝ) (x : Space d) :
    HasFDerivAt (fun z => (f z)^2) (squareSlope f x) x := by
  simp only [sq]
  exact f.hasFDerivAt.mul f.hasFDerivAt

def boxQ (y : Ratios d) : QuadraticPhase (Space d) where
  value := fun x => ∑ i, y i*((x i).1^2-(x i).2^2)
  diff := ∑ i, y i • (squareSlope (firstCoord i) - squareSlope (secondCoord i))
  correct := by
    intro x
    rw [_root_.sum_apply]
    exact HasFDerivAt.fun_sum (fun i _ =>
      ((squareD (firstCoord i) x).sub (squareD (secondCoord i) x)).const_mul (y i))

theorem boxQIdentity (y : Ratios d) (z : Site d) {M : ℝ} (p : 0<M) :
    M^2*(boxQ y).value (atScale M z) = linearForm y z := by
  simp only [boxQ,atScale,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,liftSite,
    linearForm,frequency,mul_sum]
  apply sum_congr rfl
  intro i _
  push_cast
  field_simp

def oscillatory (y : Ratios d) (f : Weight d) (s : ℝ) :=
  ∫ x, twist (boxQ y) s f x

theorem discreteTwist (y : Ratios d) (f : Weight d) {M : ℝ} (p : 0<M) (t : ℝ) :
    discrete (piTiles pairTiles d) (zoom M (twist (boxQ y) (M^2*t) f)) =
    ∑' z, sample f M z * ray y false t z := by
  apply tsum_congr
  intro z
  change phase (M^2*t*(boxQ y).value (atScale M z)) * sample f M z = _
  rw [mul_comm (M^2),mul_assoc,boxQIdentity y z p,mul_comm]
  rfl

#print axioms squareD
#print axioms boxQIdentity
#print axioms discreteTwist
end BoxCount
