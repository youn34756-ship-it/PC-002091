import RationalCondition

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n l : ℕ} {x : Ratios (n+1)}

theorem testMeans (hn : 2≤n) :
    ∀ᶠ l in atTop, ∀ w : ProductCode n (2^l),
      ‖productMean (decodeFactors w) (readLetter w.2)‖≤threshold n l := by
  obtain ⟨C,_,u⟩ := commonControl (show 0<n+2 by omega)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop C)] with l p
  intro w
  have h : 1≤(2:ℝ)^l := one_le_pow₀ (by norm_num)
  have d : (2:ℝ)≤n := by exact_mod_cast hn
  obtain ⟨B,b,r,c⟩ := u _ h
  have t := codeValid w
  rw [threshold,scoreLevel,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  apply le_of_sq_le_sq _ (by positivity)
  apply (meanProdBound (F:=decodeFactors w) (fun i => c _ (t.1 i)) (c _ t.2) b).trans
  rw [←pow_succ]
  apply r.trans
  apply (mul_le_mul_of_nonneg_right p (by positivity : 0≤((2:ℝ)^l)^((1:ℝ)/250))).trans
  rw [←Real.rpow_mul_natCast (by positivity)]
  have y := Real.rpow_le_rpow_of_exponent_le h (show (1:ℝ)+1/250≤((n:ℝ)-1/4)*↑(2:ℕ) by
    push_cast;linarith)
  rw [Real.rpow_add (by positivity),Real.rpow_one] at y
  exact y

theorem earlyCenter {F : Factors (n+1)} {g : ℝ → ℂ} {a T E : ℝ}
    (c : Continuous (fun t => testProduct F g t x))
    (p : 0≤a) (q : a≤T) (t : T≤1)
    (u : earlyScore F g a 1 x≤2*E) (v : ‖productMean F g‖≤E) :
    ‖deviation F g a T x‖ ≤ 3*E := by
  have r := intervalIntegral.integral_mono_interval (f:=fun s => ‖testProduct F g s x‖)
    (μ:=volume) le_rfl q t (ae_of_all _ (fun _ => norm_nonneg _))
    (c.norm.intervalIntegrable _ _)
  apply (norm_sub_le _ _).trans
  have s := (intervalIntegral.norm_integral_le_integral_norm (μ:=volume)
    (f:=fun s => testProduct F g s x) q).trans (r.trans u)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr q)]
  have h := (mul_le_of_le_one_left (norm_nonneg (productMean F g))
    (by linarith : T-a≤1)).trans v
  linarith

#print axioms testMeans
#print axioms earlyCenter
end BoxCount
