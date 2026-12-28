import PartialIntegration

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

open scoped FourierTransform

theorem profileInversion (f : Profile) (u : ℝ) :
    (∫ t : ℝ, 𝓕 f t * phase (t*u)) = f u := by
  have a := congrArg (fun g : Profile => g u) (FourierTransform.fourierInv_fourier_eq (F:=Profile) f)
  change 𝓕⁻ (𝓕 f) u = f u at a
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq] at a
  apply Eq.trans _ a
  apply integral_congr_ae
  filter_upwards with t
  rw [Real.inner_apply,Circle.smul_def,Real.fourierChar_apply,smul_eq_mul,phase,mul_comm]
  push_cast
  ring_nf

theorem profileStretch (f : Profile) {L : ℝ} (p : 0<L) (u : ℝ) :
    (∫ t : ℝ, 𝓕 f (t/L) * phase (t*u)) = L * f (L*u) := by
  have a := Measure.integral_comp_inv_mul_left (fun t => 𝓕 f t * phase (t*(L*u))) L
  rw [profileInversion,abs_of_pos p,Complex.real_smul] at a
  apply Eq.trans _ a
  exact integral_congr_ae (Eventually.of_forall fun t => by
    dsimp only
    rw [show L⁻¹*t=t/L by ring,show t/L*(L*u)=t*u by field_simp])

theorem profileMean (f : Profile) {L : ℝ} (p : 0<L) :
    (∫ t : ℝ, 𝓕 f (t/L)) = L * f 0 := by
  simpa [phase] using profileStretch f p 0

theorem profileIntegrable (f : Profile) {L : ℝ} (p : 0<L) :
    Integrable (fun t : ℝ => f (t/L)) := by
  simp_rw [div_eq_mul_inv]
  exact f.integrable.comp_mul_right' (inv_ne_zero p.ne')

#print axioms profileInversion
#print axioms profileStretch
#print axioms profileMean
#print axioms profileIntegrable
end BoxCount
