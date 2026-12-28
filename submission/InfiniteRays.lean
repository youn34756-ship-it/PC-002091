import SchwartzTail

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d R k : ℕ} {M N δ : ℝ}


def theta (y : Ratios d) (f : Weight d) (M : ℝ) (rev : Bool) (t : ℝ) :=
  ((M:ℂ)⁻¹)^d * ∑' z, sample f M z * ray y rev t z

def diagMean (f : Weight d) (M : ℝ) :=
  ((M:ℂ)⁻¹)^d * ∑' z, sample f M z * diagonal z

theorem rayCont (y : Ratios d) (rev : Bool) (z : Site d) :
    Continuous (fun t => ray y rev t z) := by
  have e : Continuous (signedTime rev) := by
    cases rev
    · exact continuous_id
    · exact continuous_neg
  exact Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (e.mul continuous_const)))

theorem thetaCont (y : Ratios d) (f : Weight d) (p : 0<M) (rev : Bool) :
    Continuous (theta y f M rev) := by
  apply Continuous.const_mul
  apply continuous_tsum _ (sampleSummable f p)
  · intro z t
    rw [norm_mul,ray,norm_phase,mul_one]
  · exact fun z => continuous_const.mul (rayCont y rev z)

theorem diagNorm (z : Site d) : ‖diagonal z‖≤1 := by
  unfold diagonal;split <;> norm_num

theorem seriesBound (f : Weight d) (p : 0<M) (g : Site d → ℂ)
    {B : ℝ} (u : ∀ z, ‖g z‖≤B) : Summable (fun z => sample f M z * g z) := by
  apply Summable.of_norm_bounded ((sampleSummable f p).mul_right B)
  intro z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (u z) (norm_nonneg _)

theorem centeredEq (y : Ratios d) (f : Weight d) (p : 0<M) (rev : Bool) (t : ℝ) :
    theta y f M rev t - diagMean f M =
      ((M:ℂ)⁻¹)^d * ∑' z, sample f M z * restrictRay y rev t z := by
  have h := seriesBound f p (ray y rev t) (fun z => (norm_phase _).le)
  have u := seriesBound f p diagonal diagNorm
  simp only [theta,diagMean,restrictRay,mul_sub,h.tsum_sub u]

theorem cutSeries (a g : Site d → ℂ) (s : Summable (fun z => a z*g z))
    {B : ℝ} (b : 0≤B) (w : ∀ z∉sites d R, ‖a z*g z‖≤B*gridMajorant z) :
    ‖(∑' z, a z*g z) - arraySum R a g‖ ≤ B * ∑' z : Site d, gridMajorant z := by
  let r := fun z => clipped R a z * g z
  have v (z : Site d) (h : z∉sites d R) : r z=0 := by simp [r,clipped,h]
  have c : Summable r := summable_of_ne_finset_zero v
  have u : arraySum R a g = ∑' z, r z := by
    rw [tsum_eq_sum v]
    exact sum_congr rfl (fun z h => by simp [r,clipped,h])
  rw [u,←s.tsum_sub c,←tsum_mul_left]
  apply (norm_tsum_le_tsum_norm (s.sub c).norm).trans
  apply Summable.tsum_le_tsum _ (s.sub c).norm ((gridSummable d).mul_left B)
  intro z
  by_cases h : z∈sites d R
  · simp only [r,clipped,ite_eq_left h,sub_self,norm_zero]
    exact mul_nonneg b (gridPositive z).le
  · simpa only [v z h,sub_zero] using w z h

#print axioms rayCont
#print axioms thetaCont
#print axioms diagNorm
#print axioms seriesBound
#print axioms centeredEq
#print axioms cutSeries
end BoxCount
