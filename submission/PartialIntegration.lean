import SchwartzPrimitive
import RealFourierImports

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

abbrev Profile := SchwartzMap ℝ ℂ

theorem variationScale (f : Profile) {c : ℝ} (hc : c≠0) :
    (∫ t : ℝ, ‖c • f (c*t)‖) = ∫ t : ℝ, ‖f t‖ := by
  simp only [norm_smul,integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun t => ‖f t‖),Real.norm_eq_abs,
    smul_eq_mul,abs_inv,←mul_assoc,mul_inv_cancel₀ (abs_ne_zero.mpr hc),one_mul]

theorem primitiveWeight (f : Profile) :
    ∃ A : ℝ, 0<A ∧ ∀ c : ℝ, c≠0 → ∀ a b B : ℝ, a≤b → 0≤B →
      ∀ h : ℝ → ℂ, Continuous h → (∀ t ∈ Set.Icc a b, ‖∫ u in a..t, h u‖ ≤ B) →
        ‖∫ t in a..b, f (c*t)*h t‖ ≤ A*B := by
  obtain ⟨C,p,r⟩ := schwartzDecay f 0
  let g := SchwartzMap.derivCLM ℝ ℂ f
  have z : 0≤∫ t : ℝ, ‖g t‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨C + ∫ t : ℝ, ‖g t‖,by positivity,?_⟩
  intro c hc a b B ab pos h hh w
  let u := fun t => f (c*t)
  let u' := fun t => c • g (c*t)
  let v := fun t => ∫ s in a..t, h s
  have uc : Continuous u := f.continuous.comp (continuous_const.mul continuous_id)
  have dc : Continuous u' := (g.continuous.comp ((continuous_const (y:=c)).mul continuous_id)).const_smul c
  have du (t : ℝ) : HasDerivAt u (u' t) t := by
    have ct : HasDerivAt (fun y => c*y) c t := by
      simpa using (hasDerivAt_id' t).const_mul c
    exact (f.hasDerivAt _).scomp t ct
  have dv (t : ℝ) : HasDerivAt v (h t) t :=
    intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
      (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt
  have vc : Continuous v := continuous_iff_continuousAt.mpr fun t => (dv t).continuousAt
  change ‖∫ t in a..b, u t*h t‖ ≤ _
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    uc.continuousOn vc.continuousOn (fun t _ => du t) (fun t _ => dv t)
    (dc.intervalIntegrable _ _) (hh.intervalIntegrable _ _),
    show v a=0 from intervalIntegral.integral_same, mul_zero,sub_zero,add_mul]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [norm_mul]
    exact mul_le_mul (by simpa [u] using r (c*b)) (w b ⟨ab,le_rfl⟩) (norm_nonneg _) p.le
  apply (intervalIntegral.norm_integral_le_integral_norm ab).trans
  apply (intervalIntegral.integral_mono_on (g:=fun t => ‖u' t‖*B) ab
    ((dc.mul vc).norm.intervalIntegrable _ _) ((dc.norm.mul continuous_const).intervalIntegrable _ _) ?_).trans
  · rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_of_le ab]
    apply mul_le_mul_of_nonneg_right _ pos
    have di : Integrable u' := (g.integrable.comp_mul_left' hc).smul c
    exact (setIntegral_le_integral di.norm (Eventually.of_forall fun _ => norm_nonneg _)).trans
      (variationScale g hc).le
  · intro t ht
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left (w t ht) (norm_nonneg _)

#print axioms variationScale
#print axioms primitiveWeight
end BoxCount
