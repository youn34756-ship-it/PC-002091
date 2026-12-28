import TubeLimit

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

open scoped Topology

def fiber (f : ℝ → ℂ) (ψ : Profile) (c r R : ℝ) :=
  ∫ v : ℝ, (R:ℂ)*ψ (R*(c*(v-r)))*f v

theorem fiberIdentity {c R : ℝ} (u : c≠0) (p : 0<R) (r : ℝ) (ψ : Profile) (f : ℝ → ℂ) :
    fiber f ψ c r R = (↑|c| : ℂ)⁻¹ * ∫ t, ψ t*f (r+t/R/c) := by
  let g := fun t => ψ t*f (r+t/R/c)
  have e : fiber f ψ c r R = (R:ℂ) * ∫ v, g (R*c*(v-r)) := by
    rw [fiber,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    rw [mul_assoc (R:ℂ)]
    unfold g
    rw [show r+R*c*(v-r)/R/c=v by field_simp;ring,mul_assoc]
  have j := integral_sub_right_eq_self (μ:=volume) (fun v => g (R*c*v)) r
  rw [e,j,Measure.integral_comp_mul_left g,Complex.real_smul,abs_inv,abs_mul,abs_of_pos p]
  push_cast
  rw [←mul_assoc,mul_inv_rev,mul_left_comm (R:ℂ),mul_inv_cancel₀ (by exact_mod_cast p.ne'),mul_one]

theorem fiberBound {c R A : ℝ} (u : c≠0) (p : 0<R) (r : ℝ) (ψ : Profile) {f : ℝ → ℂ}
    (h : ∀ v, ‖f v‖ ≤ A) :
    ‖fiber f ψ c r R‖ ≤ |c|⁻¹ * ((∫ t, ‖ψ t‖)*A) := by
  rw [fiberIdentity u p,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_abs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←integral_mul_const]
  apply norm_integral_le_of_norm_le (ψ.integrable.norm.mul_const A)
  filter_upwards with t
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

#print axioms fiberIdentity
#print axioms fiberBound
end BoxCount
