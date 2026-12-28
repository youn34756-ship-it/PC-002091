import CutError

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d : ℕ} {y : Ratios d}

theorem completeVolume (h : 3≤d) (p : ∀ i, 0<y i) (f : Weight d) (ψ : Profile) :
    ∃ C : ℝ, 0<C ∧ ∀ M L a : ℝ, 1≤M → 1≤L → M^((9:ℝ)/10)/2 ≤ M^2*a →
    ‖truncatedVolume y f ψ M L a - ψ 0 * oscillatoryMass y f‖ ≤ C/M^((1:ℝ)/5) := by
  obtain ⟨u,v⟩ := oscillatoryMoments h p f
  obtain ⟨C,c,t⟩ := cutError ψ
  let Z := ∫ s, |s| * ‖oscillatory y f s‖
  have z : 0≤Z := integral_nonneg fun _ => by positivity
  refine ⟨C*Z+1,by positivity,?_⟩
  intro M L a m l e
  have j : 0<M := by linarith
  let X := M^((1:ℝ)/5)
  have x : 0<X := by unfold X;positivity
  have b : X≤M^2*L := by
    apply le_trans _ (le_mul_of_one_le_right (sq_nonneg _) l)
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le m (by norm_num)
  have r : X/2 ≤ M^2*a :=
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le m
      (show (1:ℝ)/5≤9/10 by norm_num)) (by norm_num : (0:ℝ)≤2)).trans e
  let I := Set.Ioc (-(M^2*a)) (M^2*a)
  let w := fun s => ψ (s/(M^2*L))*oscillatory y f s
  have g : Continuous w := (ψ.continuous.comp
    (continuous_id.div_const _)).mul (oscillatoryCont _ _)
  have i : Integrable (I.indicator w) := (integrable_indicator_iff measurableSet_Ioc).mpr
    (g.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have o := u.const_mul (ψ 0)
  rw [truncatedVolume,intervalIntegral.integral_of_le (by linarith),←integral_indicator measurableSet_Ioc,
    oscillatoryMass,←integral_const_mul,←integral_sub i o]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono (i.sub o).norm (v.const_mul (C/X)) ?_).trans
  · rw [integral_const_mul,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) x.le
  · intro s
    have j1 := mul_le_mul_of_nonneg_right (t X _ _ x b r s) (norm_nonneg (oscillatory y f s))
    rw [mul_assoc (C/X),←norm_mul,sub_mul] at j1
    by_cases j2 : s ∈ I
    · simpa only [I,w,Pi.sub_apply,Set.indicator_of_mem j2] using j1
    simpa only [I,w,Pi.sub_apply,Set.indicator_of_notMem j2,zero_mul] using j1

#print axioms completeVolume
end BoxCount
