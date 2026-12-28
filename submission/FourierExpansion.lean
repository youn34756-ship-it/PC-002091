import ShiftEnergy

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem absoluteSpectrum {f : ℝ → ℂ} (p : Function.Periodic f 1) (c : Continuous f)
    {A : ℝ} (lip : ∀ s t, ‖f s-f t‖≤A*|s-t|) :
    Summable (fun n => ‖coefficient f n‖) := by
  have a := summable_of_sum_le (fun n : ℤ => sq_nonneg ((n:ℝ)*‖coefficient f n‖))
    (spectrumEnergy p c lip)
  have b := Real.summable_one_div_int_pow.mpr (by decide : 1<2)
  have z : Summable (fun n : ℤ => if n=0 then ‖coefficient f 0‖ else 0) :=
    summable_of_ne_finset_zero (s:={0}) (by simp;grind)
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ ((a.add b).add z)
  intro n
  by_cases e : n=0
  · simp [e]
  rw [ite_eq_right e,add_zero]
  have y : (n:ℝ)≠0 := by exact_mod_cast e
  have k := sq_nonneg ((n:ℝ)*‖coefficient f n‖-(n:ℝ)⁻¹)
  rw [sub_sq,inv_pow] at k
  field_simp at k ⊢
  rw [le_div_iff₀ (by positivity)] at k ⊢
  nlinarith [mul_nonneg (norm_nonneg (coefficient f n)) (sq_nonneg (n:ℝ))]

theorem fourierExpansion {f : ℝ → ℂ} (p : Function.Periodic f 1) (c : Continuous f)
    {A : ℝ} (lip : ∀ s t, ‖f s-f t‖≤A*|s-t|) (x : ℝ) :
    HasSum (fun n => coefficient f n * wave n x) (f x) := by
  have : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
  let F : C(AddCircle (1:ℝ),ℂ) := ⟨p.lift,continuous_coinduced_dom.mpr c⟩
  have e : fourierCoeff F=coefficient f := by
    funext n
    rw [fourierCoeff_eq_intervalIntegral F n 0,coefficient_formula,zero_add,div_one,one_smul]
    rfl
  have m : Summable (fourierCoeff F) := e.symm ▸ (absoluteSpectrum p c lip).of_norm
  have y := has_pointwise_sum_fourier_series_of_summable (f:=F) m (x : AddCircle (1:ℝ))
  rw [e] at y
  exact y

#print axioms absoluteSpectrum
#print axioms fourierExpansion
end BoxCount
