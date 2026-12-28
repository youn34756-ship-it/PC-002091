import GridInversion

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def signedTime (rev : Bool) (t : ℝ) := if rev then -t else t

def factorTest (N : ℝ) (R : ℕ) (rev : Bool) (v : ModePair) (t : ℝ) :=
  trigTest N R v.1 v.2 (signedTime rev t)

def onAxis (z : ModePair) : ℂ := if frequency z=0 then 1 else 0

theorem factorCont (N : ℝ) (R : ℕ) (rev : Bool) (v : ModePair) :
    Continuous (factorTest N R rev v) := by
  have u : Continuous (signedTime rev) := by
    cases rev
    · exact continuous_id
    · exact continuous_neg
  exact (poly_cont _ _).comp u

theorem factorMean (N : ℝ) (R : ℕ) (rev : Bool) (v : ModePair) :
    coefficient (factorTest N R rev v) 0 = (N:ℂ)⁻¹ *
      ∑ z ∈ squarePairs R, pairChar R v z * onAxis z := by
  let f := trigTest N R v.1 v.2
  have e : coefficient (factorTest N R rev v) 0=coefficient f 0 := by
    cases rev
    · rfl
    have p : Function.Periodic f 1 := by
      intro x
      simp only [f,trigTest,poly,period_wave]
    rw [zeroCoeff,zeroCoeff]
    change (∫ x in (0:ℝ)..1, f (-x))=_
    rw [intervalIntegral.integral_comp_neg,neg_zero]
    simpa using p.intervalIntegral_add_eq (-1) 0
  rw [e];unfold f trigTest;rw [poly_coeff,sum_filter,mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases h : frequency z=0 <;> simp [h,onAxis,weight,pairChar]

theorem factorEval (N : ℝ) (R : ℕ) (rev : Bool) (v : ModePair) (t : ℝ) :
    factorTest N R rev v t = (N:ℂ)⁻¹ *
      ∑ z ∈ squarePairs R, pairChar R v z * wave (frequency z) (signedTime rev t) := by
  simp only [factorTest,trigTest,poly,weight,mul_sum,pairChar,mul_assoc]

variable {d : ℕ}

def linearForm (y : Ratios d) (z : Site d) :=
  ∑ i, y i * (frequency (z i):ℝ)

def diagonal (z : Site d) : ℂ := if ∀ i, frequency (z i)=0 then 1 else 0

def ray (y : Ratios d) (rev : Bool) (t : ℝ) (z : Site d) :=
  phase (signedTime rev t * linearForm y z)

theorem phaseSum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert i s h ih => rw [sum_insert h,prod_insert h,phase_add,ih]

theorem rayAsProduct (y : Ratios d) (rev : Bool) (t : ℝ) (z : Site d) :
    ray y rev t z=∏ i, wave (frequency (z i)) (signedTime rev (t*y i)) := by
  rw [ray,linearForm,mul_sum,phaseSum]
  apply prod_congr rfl
  intro i _
  rw [wave_phase]
  congr 1
  cases rev <;> simp only [signedTime,Bool.false_eq_true,ite_false,ite_true] <;> ring

#print axioms factorCont
#print axioms factorMean
#print axioms factorEval
#print axioms phaseSum
#print axioms rayAsProduct
end BoxCount
