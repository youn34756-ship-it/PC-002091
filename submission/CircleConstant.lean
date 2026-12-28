import HeightRoutine

open MeasureTheory Filter Finset
namespace BoxCount

def piQ (m : ℕ) : ℚ :=
  4 * ∑ i ∈ range m, (1/(m:ℚ)) * (1/(1+(i*(1/(m:ℚ)))^2))

theorem piSize {m : ℕ} (h : 0<m) : 0≤piQ m ∧ piQ m≤4 := by
  have p : 0<(m:ℚ) := by exact_mod_cast h
  unfold piQ
  refine ⟨by positivity,?_⟩
  apply le_trans (b:=4*∑ _i ∈ range m, 1/(m:ℚ))
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum
    intro i _
    apply mul_le_of_le_one_right (by positivity)
    exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (i*(1/(m:ℚ)))])
  rw [sum_const,card_range,nsmul_eq_mul]
  field_simp
  exact le_rfl

theorem arcDifference (x y : ℝ) :
    |1/(1+x^2)-1/(1+y^2)|≤|x-y| := by
  have e : |y+x|≤(1+x^2)*(1+y^2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x+1/2),sq_nonneg (x-1/2),
      sq_nonneg (y+1/2),sq_nonneg (y-1/2),sq_nonneg (x*y)]
  rw [show 1/(1+x^2)-1/(1+y^2)=(x-y)*(-(y+x))/((1+x^2)*(1+y^2)) by
        field_simp;ring,
      abs_div,abs_mul,abs_neg,abs_of_pos (by positivity : 0<(1+x^2)*(1+y^2)),
      div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left e (abs_nonneg _)

theorem piAccuracy {m : ℕ} (h : 0<m) :
    |Real.pi-(piQ m:ℝ)|≤4*(1/(m:ℝ)) := by
  have p : 0<(m:ℝ) := by exact_mod_cast h
  let f := fun x : ℝ => 1/(1+x^2)
  have c : Continuous f :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun x => by change (1:ℝ)+x^2≠0;positivity)
  have u : (∫ t in (0:ℝ)..1, f t)=Real.pi/4 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=Real.arctan)
      (fun x _ => Real.hasDerivAt_arctan x) (c.intervalIntegrable _ _),
      Real.arctan_zero,Real.arctan_one,sub_zero]
  let a := fun i : ℕ => f (i*(1/(m:ℝ)))
  have v (i : ℕ) (t : ℝ) (e : |t-(0+i*(1/(m:ℝ)))|≤1/(m:ℝ)) :
      ‖f t-a i‖≤1/(m:ℝ) := by
    rw [zero_add] at e
    rw [Real.norm_eq_abs]
    exact (arcDifference _ _).trans e
  have j := leftError c (by positivity : 0≤1/(m:ℝ)) v m
  rw [mul_one_div_cancel p.ne',zero_add,mul_one,u,Real.norm_eq_abs] at j
  have e : (piQ m:ℝ)=4*∑ i ∈ range m, (1/(m:ℝ)) • a i := by
    simp [piQ,a,f,smul_eq_mul]
  rw [e,show Real.pi-4*(∑ i ∈ range m, (1/(m:ℝ)) • a i)=
    4*(Real.pi/4-∑ i ∈ range m, (1/(m:ℝ)) • a i) by ring,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact mul_le_mul_of_nonneg_left j (by norm_num)

#print axioms piSize
#print axioms arcDifference
#print axioms piAccuracy
end BoxCount
