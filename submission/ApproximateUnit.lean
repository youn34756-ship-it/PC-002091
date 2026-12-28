import MeanSpacing

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

open scoped FourierTransform Topology

theorem unitProfile : ∃ ψ : Profile, (∫ t, ψ t)=1 := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let f : Profile := (b.hasCompactSupport.comp_left (g:=Complex.ofRealCLM)
    (map_zero _)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨𝓕⁻ f,?_⟩
  rw [←transformZero,FourierTransform.fourier_fourierInv_eq]
  change (b 0 : ℂ)=1
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
  norm_num

def stretchIndex (m : ℕ) : ℝ := (m:ℝ)+1

theorem stretchPos (m) : 0<stretchIndex m := by unfold stretchIndex;positivity

theorem stretchInfinity : Tendsto stretchIndex atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem flatLimit (J : ℝ → ℂ) (h : Integrable J) (ψ : Profile) :
    Tendsto (fun m => ∫ s, ψ (s/stretchIndex m)*J s)
      atTop (𝓝 (ψ 0 * ∫ s, J s)) := by
  obtain ⟨A,a,w⟩ := schwartzDecay ψ 0
  rw [←integral_const_mul]
  refine tendsto_integral_of_dominated_convergence (fun s => A*‖J s‖)
    (fun m => ((ψ.continuous.comp (continuous_id.div_const _)).aestronglyMeasurable.mul
      h.aestronglyMeasurable)) (h.norm.const_mul A) ?_ ?_
  · intro m
    filter_upwards with s
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using w (s/stretchIndex m)) (norm_nonneg _)
  filter_upwards with s
  exact (ψ.continuous.continuousAt.tendsto.comp
    (stretchInfinity.const_div_atTop s)).mul_const _

#print axioms unitProfile
#print axioms stretchPos
#print axioms stretchInfinity
#print axioms flatLimit
end BoxCount
