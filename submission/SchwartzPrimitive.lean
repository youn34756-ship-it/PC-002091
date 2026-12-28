import SeriesError

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n d l : ℕ} {x : Ratios (n+1)} {M N T : ℝ}


theorem finitePrimitive (hn : 2≤n) (d : testLimits x) (f : Weight (n+2)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ l in atTop, ∀ M : ℝ, 2^l≤M → M≤2*2^l →
      ∀ rev : Bool, ∀ T : ℝ, startTime l≤T → T≤upperTime n l →
      ‖∫ t in startTime l..T, finiteOsc n l (sample f M) rev x t‖ ≤
        C*escapePower n (2^l) + C := by
  obtain ⟨A,a,i⟩ := lowSum hn d f
  obtain ⟨B,b,j⟩ := highSum (x:=x) f
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [i] with l q
  intro M lo hi rev T u v
  rw [finiteIntegrated]
  change ‖∑ z ∈ allModes n l, modeTerm f l M rev x T z‖ ≤ _
  rw [←sum_filter_add_sum_filter_not _ (fun z => z∈passband n l)]
  apply (norm_add_le _ _).trans
  apply (add_le_add (q M rev T u v) (j l M lo hi rev T u v)).trans
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by unfold escapePower;positivity))
    (by linarith)

theorem schwartzPrimitive (hn : 2≤n) (p : ∀ i, 0<x i) (g : arithmeticCondition x)
    (f : Weight (n+2)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ l in atTop, ∀ M : ℝ, 2^l≤M → M≤2*2^l →
      ∀ rev : Bool, ∀ T : ℝ, startTime l≤T → T≤upperTime n l →
      ‖∫ t in startTime l..T, theta (sector x) f M rev t - diagMean f M‖ ≤
        C*escapePower n (2^l) := by
  obtain ⟨A,a,i⟩ := finitePrimitive hn (arithmeticLimits hn p g) f
  obtain ⟨B,b,j⟩ := seriesError (x:=x) f
  refine ⟨2*A+3*B,by positivity,?_⟩
  filter_upwards [i] with l q
  intro M lo hi rev T u v
  let N := (2:ℝ)^l
  have h : 1≤N := one_le_pow₀ (by norm_num)
  have r : 0<N := by linarith
  have m := r.trans_le lo
  let s := scaleFactor (n+2) N M
  let F := finiteOsc n l (sample f M) rev x
  let H := fun t => theta (sector x) f M rev t - diagMean f M
  have hc : Continuous H := (thetaCont _ _ m rev).sub continuous_const
  have fc : Continuous F := by
    simp only [F,funext (finiteExpansion n l (sample f M) rev x)]
    exact continuous_finsetSum _ (fun z _ => continuous_const.mul (testedCont _ _ _ z x))
  have k : ‖∫ t in startTime l..T, H t - s*F t‖ ≤ 3*B := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const
      (C:=B/N^(n+1)) (fun t _ => j l M lo hi rev t)).trans
    apply (mul_le_mul_of_nonneg_left (crudeTime u v) (by positivity)).trans
    change B/N^(n+1)*(3*N^(n+1))≤_
    exact le_of_eq (by field_simp)
  rw [intervalIntegral.integral_sub (g:=fun t => s*F t) (hc.intervalIntegrable _ _)
    ((continuous_const.mul fc).intervalIntegrable _ _),intervalIntegral.integral_const_mul] at k
  have w := mul_le_of_le_one_left (norm_nonneg (∫ t in startTime l..T, F t))
    (scaleBound (n+2) r lo)
  rw [←norm_mul] at w
  apply (norm_le_norm_sub_add _ _).trans
  apply (add_le_add k (w.trans (q M lo hi rev T u v))).trans
  have y : 1≤escapePower n (2^l) :=
    Real.one_le_rpow h (by have : (2:ℝ)≤n := (by exact_mod_cast hn);linarith)
  linarith only [mul_le_mul_of_nonneg_left y (show 0≤A+3*B by positivity)]

#print axioms finitePrimitive
#print axioms schwartzPrimitive
end BoxCount
