import FiniteModes

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem blockBound {a b : ℝ} (h : a<b) {f g : ℝ → ℂ}
    (s : Summable (fun n => ‖coefficient f n‖)) (hg : Continuous g)
    (S : Finset ℤ) (r : ℝ) :
    ‖blockSum f g a b S r‖ ≤ (∑' n, ‖coefficient f n‖)*(∫ t in a..b, ‖g t‖) := by
  have e (y : ℝ) : ‖spectral g a b y‖≤∫ t in a..b, ‖g t‖ := by
    apply intervalIntegral.norm_integral_le_of_norm_le h.le _ (hg.norm.intervalIntegrable _ _)
    exact ae_of_all _ (by intro t _;simp only [norm_mul,norm_phase,one_mul];exact le_rfl)
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (s.sum_le_tsum S (fun _ _ => norm_nonneg _))
    (intervalIntegral.integral_nonneg h.le (fun _ _ => norm_nonneg _)))
  rw [sum_mul]
  apply sum_le_sum
  intro n _
  rw [norm_mul]
  exact mul_le_mul (mode_le f _) (e _) (norm_nonneg _) (norm_nonneg _)

theorem oneRatio {a b : ℝ} (h : a<b) {f g : ℝ → ℂ}
    (p : Function.Periodic f 1) (c : Continuous f) {L : ℝ} (lip : ∀ s t, ‖f s-f t‖≤L*|s-t|)
    (summ : Summable (weightedTerm f)) (hg : Continuous g) {A : ℝ} (hA : 0≤A) :
    (∫ r in (0:ℝ)..A, ‖interaction f g a b r‖^2) ≤
      (∑' n : ℤ, weightedTerm f n)^2 * ∫ t in a..b, ‖g t‖^2 := by
  let B := (∑' n, ‖coefficient f n‖)*(∫ t in a..b, ‖g t‖)
  let F (S : Finset ℤ) (r : ℝ) := ‖blockSum f g a b S r‖^2
  have lim (r : ℝ) : Tendsto (fun S => F S r) atTop (nhds (‖interaction f g a b r‖^2)) :=
    (interactionSeries h p c lip hg r).norm.pow 2
  have meas (S : Finset ℤ) : Continuous (F S) := (blockContinuous f hg a b S).norm.pow 2
  have bnd (S : Finset ℤ) (r : ℝ) : ‖F S r‖ ≤ B^2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (blockBound h (absoluteSpectrum p c lip) hg S r) 2
  have t := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ:=volume) (a:=(0:ℝ)) (b:=A) (l:=(atTop : Filter (Finset ℤ)))
    (F:=F) (f:=fun r => ‖interaction f g a b r‖^2) (fun _ => B^2)
    (Eventually.of_forall (fun S => (meas S).aestronglyMeasurable))
    (Eventually.of_forall (fun S => ae_of_all _ (fun r _ => bnd S r)))
    intervalIntegrable_const (ae_of_all _ (fun r _ => lim r))
  refine le_of_tendsto t (Eventually.of_forall ?_)
  intro S
  apply (blockIntegral h f hg hA S).trans
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg (fun i _ => term_pos f i))
      (summ.sum_le_tsum S (fun i _ => term_pos f i)) _)
    (intervalIntegral.integral_nonneg h.le (fun _ _ => sq_nonneg _))

#print axioms blockBound
#print axioms oneRatio
end BoxCount
