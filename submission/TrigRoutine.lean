import RationalPhase

open MeasureTheory Filter Finset
namespace BoxCount

def phaseSteps (n l : ℕ) := 136*(2*radiusQ n l+1)^2*ticks n l

def angleQ (R : ℕ) (a b : ℤ) (s : ℚ) (z : ModePair) : ℚ :=
  ((a:ℚ)*z.1+b*z.2)/(2*R+1)+(frequency z:ℚ)*s

def trigQ (n l : ℕ) (a b : ℤ) (s : ℚ) : PairQ :=
  let R := radiusQ n l
  scaleQ (1/2^l) (∑ z ∈ squarePairs R, phaseQ (phaseSteps n l) (angleQ R a b s z))

theorem phaseBudget (n l : ℕ) :
    8≤phaseSteps n l ∧
    ((squarePairs (radiusQ n l)).card:ℝ)*(136/(phaseSteps n l:ℝ))≤timeStep n l := by
  have h : 0<ticks n l := by unfold ticks;positivity
  constructor
  · unfold phaseSteps
    have e : 1≤(2*radiusQ n l+1)^2*ticks n l := by
      exact Nat.succ_le_of_lt (by positivity)
    rw [mul_assoc];omega
  rw [squareSize,phaseSteps,←stepQcast,stepQ]
  push_cast
  exact le_of_eq (by field_simp)

theorem angleCast (R : ℕ) (a b : ℤ) (s : ℚ) (z : ModePair) :
    (angleQ R a b s z:ℝ) =
      ((a:ℝ)*z.1+b*z.2)/(2*R+1)+(frequency z:ℝ)*s := by
  unfold angleQ
  push_cast
  rfl

theorem trigAccuracy (n l : ℕ) (a b : ℤ) (s : ℚ) :
    ‖trigTest (2^l) (radius (2^l) (smallExponent (n+2))) a b s-
      embedQ (trigQ n l a b s)‖≤timeStep n l := by
  rw [←radiusEq,trigTest_eq,trigQ,scaleEmbed,Complex.real_smul,map_sum]
  have v : (((1/2^l:ℚ):ℝ):ℂ) = (((2:ℝ)^l:ℝ):ℂ)⁻¹ := by
    push_cast;rw [one_div]
  rw [v,←mul_sub,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0<(2:ℝ)^l),←sum_sub_distrib]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))))
  apply (norm_sum_le _ _).trans
  obtain ⟨h,p⟩ := phaseBudget n l
  apply le_trans _ p
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro z _
  rw [←angleCast]
  exact phaseAccuracy h _

#print axioms phaseBudget
#print axioms angleCast
#print axioms trigAccuracy
end BoxCount
