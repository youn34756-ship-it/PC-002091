import SignedFactors

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d n : ℕ}

def restrictRay (y : Ratios d) (rev : Bool) (t : ℝ) (z : Site d) :=
  ray y rev t z - diagonal z

def sector (x : Ratios (n+1)) : Ratios (n+2) := Fin.cons 1 x

def coordTests (N : ℝ) (R : ℕ) (rev : Bool) (v : Site (n+2)) : Factors (n+1) :=
  fun i => factorTest N R rev (v i.succ)

theorem diagProduct (z : Site d) : diagonal z=∏ i, onAxis (z i) := by
  simp only [onAxis,prod_ite_zero,mem_univ,forall_const,prod_const_one,diagonal]

theorem tensorSum (N : ℝ) (R : ℕ) (v : Site d) (f : Fin d → ModePair → ℂ) :
    (∏ i, (N:ℂ)⁻¹ * ∑ a ∈ squarePairs R, pairChar R (v i) a * f i a) =
      ((N:ℂ)⁻¹)^d*arraySum R (kernel R v) (fun z => ∏ i, f i (z i)) := by
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_univ_sum]
  simp only [arraySum,sites,kernel,prod_mul_distrib]

theorem tensorRay (N : ℝ) (R : ℕ) (rev : Bool) (v : Site (n+2)) (x : Ratios (n+1)) (t : ℝ) :
    testProduct (coordTests N R rev v) (factorTest N R rev (v 0)) t x =
      ((N:ℂ)⁻¹)^(n+2)*arraySum R (kernel R v) (ray (sector x) rev t) := by
  have e := tensorSum N R v (fun i z => wave (frequency z) (signedTime rev (t*sector x i)))
  have w : ray (sector x) rev t = fun z => ∏ i, wave (frequency (z i))
      (signedTime rev (t*sector x i)) := funext (rayAsProduct _ _ _)
  rw [w,←e,Fin.prod_univ_succ]
  simp only [testProduct,coordTests,factorEval,sector,Fin.cons_succ,Fin.cons_zero,mul_one]
  exact mul_comm _ _

theorem tensorDiagonal (N : ℝ) (R : ℕ) (rev : Bool) (v : Site (n+2)) :
    productMean (coordTests N R rev v) (factorTest N R rev (v 0)) =
      ((N:ℂ)⁻¹)^(n+2)*arraySum R (kernel R v) diagonal := by
  have e := tensorSum N R v (fun _ => onAxis)
  rw [show (diagonal : Site (n+2) → ℂ) = fun z => ∏ i, onAxis (z i) from funext diagProduct,
    ←e,Fin.prod_univ_succ]
  simp only [productMean,coordTests,factorMean]
  exact mul_comm _ _

def tested (N : ℝ) (R : ℕ) (rev : Bool) (v : Site (n+2)) (x : Ratios (n+1)) (t : ℝ) :=
  testProduct (coordTests N R rev v) (factorTest N R rev (v 0)) t x -
  productMean (coordTests N R rev v) (factorTest N R rev (v 0))

theorem testIdentity (N : ℝ) (R : ℕ) (rev : Bool) (v : Site (n+2)) (x : Ratios (n+1)) (t : ℝ) :
    tested N R rev v x t =
      ((N:ℂ)⁻¹)^(n+2)*arraySum R (kernel R v) (restrictRay (sector x) rev t) := by
  simp only [tested,tensorRay,tensorDiagonal,arraySum,restrictRay,mul_sub,sum_sub_distrib]

theorem testedCont (N : ℝ) (R : ℕ) (rev : Bool) (v : Site (n+2)) (x : Ratios (n+1)) :
    Continuous (tested N R rev v x) :=
  (product_fixed (F:=coordTests N R rev v) (fun _ => factorCont _ _ _ _)
    (factorCont _ _ _ _) x).sub continuous_const

#print axioms diagProduct
#print axioms tensorSum
#print axioms tensorRay
#print axioms tensorDiagonal
#print axioms testIdentity
#print axioms testedCont
end BoxCount
