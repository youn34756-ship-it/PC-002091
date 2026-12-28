import FourierProfile

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n d l : ℕ} {x : Ratios (n+1)} {M N T L : ℝ}

open scoped FourierTransform


def weightedCount (y : Ratios d) (f : Weight d) (ψ : Profile) (M L : ℝ) :=
  ∑' z, sample f M z * ψ (L*linearForm y z)

def signCount (f : Weight d) (M : ℝ) :=
  ∑' z, sample f M z * diagonal z

theorem countSummable (y : Ratios d) (f : Weight d) (ψ : Profile) (p : 0<M) (L : ℝ) :
    Summable (fun z => sample f M z * ψ (L*linearForm y z)) := by
  obtain ⟨C,_,e⟩ := schwartzDecay ψ 0
  apply seriesBound f p _ (B:=C)
  intro z
  simpa using e (L*linearForm y z)

theorem productIntegrable (ψ : Profile) (p : 0<L) {F : ℝ → ℂ}
    (h : Continuous F) {C : ℝ} (b : ∀ t, ‖F t‖≤C) :
    Integrable (fun t => ψ (t/L) * F t) := by
  apply ((profileIntegrable ψ p).norm.mul_const C).mono'
    ((ψ.continuous.comp (continuous_id.div_const _)).mul h).aestronglyMeasurable
  filter_upwards with t
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (b t) (norm_nonneg _)

theorem countIntegral (y : Ratios d) (f : Weight d) (ψ : Profile) (p : 0<M) (q : 0<L) :
    (∫ t : ℝ, 𝓕 ψ (t/L) * theta y f M false t) =
      ((M:ℂ)⁻¹)^d * (L * weightedCount y f ψ M L) := by
  let F := fun z t => 𝓕 ψ (t/L) * (sample f M z * ray y false t z)
  have e (z : Site d) (t : ℝ) : ‖sample f M z * ray y false t z‖ = ‖sample f M z‖ := by
    rw [norm_mul,ray,norm_phase,mul_one]
  have i (z : Site d) : Integrable (F z) :=
    productIntegrable (𝓕 ψ) q (continuous_const.mul (rayCont y false z))
      (fun t => (e z t).le)
  have j : Summable (fun z => ∫ t, ‖F z t‖) := by
    simp only [F,norm_mul,ray,norm_phase,mul_one,integral_mul_const]
    exact (sampleSummable f p).mul_left _
  have w := integral_tsum_of_summable_integral_norm i j
  have k (z : Site d) : (∫ t, F z t) = L * (sample f M z * ψ (L*linearForm y z)) := by
    simp only [F,ray,signedTime,Bool.false_eq_true,ite_false]
    simp_rw [mul_left_comm _ (sample f M z)]
    rw [integral_const_mul,profileStretch ψ q,mul_left_comm]
  simp_rw [k] at w
  rw [tsum_mul_left] at w
  unfold theta weightedCount
  simp_rw [mul_left_comm _ (((M:ℂ)⁻¹)^d)]
  rw [integral_const_mul,w]
  simp only [F,tsum_mul_left]

#print axioms countSummable
#print axioms productIntegrable
#print axioms countIntegral
end BoxCount
