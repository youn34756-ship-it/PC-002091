import ScoreTransfer

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {A B a b : ℝ} {F : Factors n} {g : ℝ → ℂ}


theorem fixedProductNorm {M : ℝ} (hm : 0≤M)
    (k : ∀ i t, ‖F i t‖≤M) (z : ∀ t, ‖g t‖≤M)
    (t : ℝ) (x : Ratios n) :
    ‖testProduct F g t x‖ ≤ M^(n+1) := by
  rw [testProduct,norm_mul,norm_prod,pow_succ]
  apply mul_le_mul _ (z _) (norm_nonneg _) (by positivity)
  simpa using prod_le_prod₀ (s:=univ) (f:=fun i => ‖F i (t*x i)‖) (g:=fun _ => M)
    (fun _ _ => norm_nonneg _) (fun i _ => k i _)

theorem meanProductNorm {M : ℝ} (hm : 0≤M)
    (k : ∀ i t, ‖F i t‖≤M) (z : ∀ t, ‖g t‖≤M) :
    ‖productMean F g‖ ≤ M^(n+1) := by
  have e (f : ℝ → ℂ) (d : ∀ t, ‖f t‖≤M) : ‖coefficient f 0‖≤M := by
    rw [zeroCoeff]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
      (f:=f) (C:=M) (fun t _ => d t)
  rw [productMean,norm_mul,norm_prod,pow_succ]
  apply mul_le_mul _ (e g z) (norm_nonneg _) (by positivity)
  simpa using prod_le_prod₀ (s:=univ) (f:=fun i => ‖coefficient (F i) 0‖) (g:=fun _ => M)
    (fun _ _ => norm_nonneg _) (fun i _ => e (F i) (k i))

theorem endpointCost {M : ℝ} (hm : 0≤M)
    (k : ∀ i t, ‖F i t‖≤M) (z : ∀ t, ‖g t‖≤M) (x : Ratios n) :
    ‖deviation F g a b x‖ ≤ 2*M^(n+1)*|b-a| := by
  unfold deviation
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  apply (add_le_add (intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun t => testProduct F g t x) (a:=a) (b:=b) (C:=M^(n+1))
    (fun t _ => fixedProductNorm hm k z t x))
    (mul_le_mul_of_nonneg_left (meanProductNorm hm k z) (abs_nonneg _))).trans
  exact le_of_eq (by ring)

theorem endpointSmall (n : ℕ) :
    ∀ᶠ l in atTop, 2*(25*((2:ℝ)^l)^2)^(n+2)*timeStep n l≤1 := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop (2*25^(n+2)))] with l e
  have h : 1≤(2:ℝ)^l := one_le_pow₀ (by norm_num)
  rw [timeStep,mul_one_div,div_le_one (by positivity),mul_pow (25:ℝ),←mul_assoc,
    ←pow_mul ((2:ℝ)^l) 2]
  apply (mul_le_mul_of_nonneg_right e (by positivity : 0≤((2:ℝ)^l)^(2*(n+2)))).trans
  rw [←pow_succ',Nat.mul_comm (meshBlock (n+1)),pow_mul (2:ℝ) l]
  exact pow_le_pow_right₀ h (by unfold meshBlock;omega)

#print axioms fixedProductNorm
#print axioms meanProductNorm
#print axioms endpointCost
#print axioms endpointSmall
end BoxCount
