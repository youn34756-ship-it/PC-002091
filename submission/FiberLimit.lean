import FiberChange

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

open scoped Topology

theorem fiberLimit {c A : ℝ} (u : c≠0) (r : ℝ) {ψ : Profile} (e : (∫ t, ψ t)=1)
    {f : ℝ → ℂ} (v : Continuous f) (h : ∀ x, ‖f x‖ ≤ A) :
    Tendsto (fun m => fiber f ψ c r (stretchIndex m)) atTop (𝓝 ((↑|c| : ℂ)⁻¹ * f r)) := by
  simp_rw [fiberIdentity u (stretchPos _) r ψ f]
  apply Tendsto.const_mul
  have a : (∫ t, ψ t*f r)=f r := by rw [integral_mul_const,e,one_mul]
  conv => rhs;rw [←a]
  refine tendsto_integral_of_dominated_convergence (fun t => ‖ψ t‖*A)
    (fun m => (ψ.continuous.mul (v.comp (continuous_const.add
      ((continuous_id.div_const _).div_const _)))).aestronglyMeasurable)
      (ψ.integrable.norm.mul_const A) ?_ ?_
  · intro m
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
  filter_upwards with t
  have l : Tendsto (fun m => r+t/stretchIndex m/c) atTop (𝓝 r) := by
    simpa using ((stretchInfinity.const_div_atTop t).div_const c).const_add r
  exact (v.continuousAt.tendsto.comp l).const_mul _

#print axioms fiberLimit
end BoxCount
