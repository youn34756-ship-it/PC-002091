import OscillatoryMoments

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

open scoped FourierTransform

theorem profileSlope (f : Profile) :
    ∃ C : ℝ, 0<C ∧ ∀ s : ℝ, ‖f s-f 0‖≤C*|s| := by
  obtain ⟨C,c,h⟩ := schwartzDecay (SchwartzMap.derivCLM ℝ ℂ f) 0
  have w (t : ℝ) (_ : t∈Set.univ) : ‖deriv f t‖ ≤ C := by
    have e := h t
    rw [pow_zero,mul_one] at e
    exact e
  refine ⟨C,c,fun s => ?_⟩
  simpa using (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (f.hasDerivAt t).differentiableAt) w (Set.mem_univ 0) (Set.mem_univ s)

theorem cutError (f : Profile) :
    ∃ C : ℝ, 0<C ∧ ∀ X B R : ℝ, 0<X → X≤B → X/2≤R → ∀ s : ℝ,
      ‖(Set.Ioc (-R) R).indicator (fun t => f (t/B)) s - f 0‖ ≤ C/X*|s| := by
  obtain ⟨A,a,h⟩ := profileSlope f
  refine ⟨A+2*‖f 0‖,by positivity,?_⟩
  intro X B R p q t s
  by_cases e : s∈Set.Ioc (-R) R
  · rw [Set.indicator_of_mem e]
    apply (h _).trans
    rw [abs_div,abs_of_pos (p.trans_le q),←mul_div_assoc,div_mul_eq_mul_div]
    apply div_le_div₀ (by positivity) _ p q
    nlinarith [mul_nonneg (norm_nonneg (f 0)) (abs_nonneg s)]
  rw [Set.indicator_of_notMem e,zero_sub,norm_neg,div_mul_eq_mul_div,le_div_iff₀ p]
  have v : R≤|s| := by
    by_contra! j
    exact e ⟨(abs_lt.mp j).1,(abs_lt.mp j).2.le⟩
  nlinarith [mul_le_mul_of_nonneg_left (show X≤2*|s| by linarith) (norm_nonneg (f 0)),
    mul_nonneg a.le (abs_nonneg s)]

theorem transformZero (f : Profile) : 𝓕 f 0 = ∫ t, f t := by
  rw [SchwartzMap.fourier_coe,Real.fourier_eq]
  simp

#print axioms profileSlope
#print axioms cutError
#print axioms transformZero
end BoxCount
