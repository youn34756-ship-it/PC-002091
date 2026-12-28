import IntervalEnergy

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def mode (f : ℝ → ℂ) (n : ℤ) := if n=0 then (0:ℂ) else coefficient f n

theorem mode_le (f : ℝ → ℂ) (n : ℤ) : ‖mode f n‖≤ ‖coefficient f n‖ := by
  unfold mode;split <;> simp

theorem zeroCoeff (f : ℝ → ℂ) : coefficient f 0=∫ x in (0:ℝ)..1, f x := by
  simp only [coefficient_formula,wave,neg_zero,fourier_zero,one_mul]

theorem centeredExpansion {f : ℝ → ℂ} (p : Function.Periodic f 1) (c : Continuous f)
    {A : ℝ} (lip : ∀ s t, ‖f s-f t‖≤A*|s-t|) (x : ℝ) :
    HasSum (fun n => mode f n * wave n x) (f x-coefficient f 0) := by
  refine ((fourierExpansion p c lip x).sub (hasSum_ite_eq (0:ℤ) (coefficient f 0))).congr_fun ?_
  intro i
  by_cases e : i=0
  · simp only [e,mode,ite_true,wave,fourier_zero,mul_one,sub_self]
  · simp [mode,e]

def interaction (f g : ℝ → ℂ) (a b r : ℝ) :=
  ∫ t in a..b, (f (t*r)-coefficient f 0)*g t

theorem interaction_cont {f g : ℝ → ℂ} (c : Continuous f) (hg : Continuous g) (a b : ℝ) :
    Continuous (interaction f g a b) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun r t => (f (t*r)-coefficient f 0)*g t)
  unfold Function.uncurry;fun_prop

theorem interactionSeries {a b : ℝ} (h : a<b) {f g : ℝ → ℂ}
    (p : Function.Periodic f 1) (c : Continuous f) {A : ℝ} (lip : ∀ s t, ‖f s-f t‖≤A*|s-t|)
    (hg : Continuous g) (r : ℝ) :
    HasSum (fun n : ℤ => mode f n*spectral g a b (n*r)) (interaction f g a b r) := by
  let μ := volume.restrict (Set.Ioc a b)
  let F (n : ℤ) (t : ℝ) := mode f n*wave n (t*r)*g t
  have u (n : ℤ) : Integrable (F n) μ := by
    have w : Continuous (F n) :=
      (continuous_const.mul ((wave_cont n).comp (continuous_id.mul continuous_const))).mul hg
    exact w.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have z : Summable (fun n => ∫ t, ‖F n t‖ ∂μ) := by
    have y (n : ℤ) : (∫ t, ‖F n t‖ ∂μ)=‖mode f n‖*(∫ t, ‖g t‖ ∂μ) := by
      simp only [F,norm_mul,norm_wave,mul_one,integral_const_mul]
    simp_rw [y]
    exact ((absoluteSpectrum p c lip).of_nonneg_of_le (fun _ => norm_nonneg _) (mode_le f)).mul_right _
  have t := hasSum_integral_of_summable_integral_norm u z
  have w (x : ℝ) : (∑' n, F n x)=(f (x*r)-coefficient f 0)*g x :=
    ((centeredExpansion p c lip (x*r)).mul_right (g x)).tsum_eq
  simp_rw [w] at t
  rw [interaction,intervalIntegral.integral_of_le h.le]
  refine t.congr_fun ?_
  intro n
  rw [spectral,←intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le h.le]
  unfold F μ
  apply integral_congr_ae
  exact ae_of_all _ (by intro x;dsimp only;rw [wave_phase,show (n:ℝ)*(x*r)=n*r*x by ring,mul_assoc (mode f n)])

#print axioms mode_le
#print axioms zeroCoeff
#print axioms centeredExpansion
#print axioms interaction_cont
#print axioms interactionSeries
end BoxCount
