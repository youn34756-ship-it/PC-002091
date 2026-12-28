import FourierCount

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n d l : ℕ} {x : Ratios (n+1)} {M N T L : ℝ}

open scoped FourierTransform


theorem arrayBound (f : Weight d) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℝ, 1≤M → ∀ g : Site d → ℂ, (∀ z, ‖g z‖≤2) →
      ‖((M:ℂ)⁻¹)^d * ∑' z, sample f M z*g z‖ ≤ C*M^(4*d) := by
  obtain ⟨C,c,t⟩ := sampleTail f (4*d)
  obtain ⟨B,b,u⟩ := schwartzDecay f 0
  let A := ∑' z : Site d, gridMajorant z
  have a : 0<A := (gridSummable _).tsum_pos (fun z => (gridPositive z).le) 0 (gridPositive _)
  let D := ((sites d 1).card:ℝ)*(B*2)
  have e : 0≤D := by unfold D; positivity
  refine ⟨C*2^(4*d)*2*A+D,by positivity,?_⟩
  intro M h g w
  have m : 0<M := by linarith
  have v : ‖arraySum 1 (sample f M) g‖≤D := by
    apply (norm_sum_le _ _).trans
    unfold D
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro z _
    rw [norm_mul]
    exact mul_le_mul (by simpa [sample] using u (atScale M z)) (w z) (norm_nonneg _) b.le
  have q : ‖(∑' z, sample f M z*g z) - arraySum 1 (sample f M) g‖ ≤
      C*M^(4*d)*2^(4*d)*2*A := by
    apply cutSeries _ _ (seriesBound f m g w) (by positivity)
    intro z hz
    have l : 1≤‖liftSite z‖ := by simpa using (lt_of_not_ge (mt insideSample hz)).le
    have y := mul_le_mul_of_nonneg_left (gridLower l) (norm_nonneg (sample f M z))
    rw [mul_pow (2:ℝ),mul_one] at y
    have r := mul_le_mul_of_nonneg_left (t M m z)
      (by have := gridPositive z;positivity : 0≤gridMajorant z*2^(4*d))
    rw [norm_mul,mul_right_comm _ (2:ℝ)]
    exact mul_le_mul (by linarith only [y,r]) (w z) (norm_nonneg _)
      (by have := gridPositive z;positivity)
  rw [norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos m]
  apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ h))).trans
  apply (norm_le_norm_sub_add _ _).trans
  apply (add_le_add q v).trans
  linarith only [le_mul_of_one_le_right e (one_le_pow₀ h (n:=4*d))]

theorem thetaBound (f : Weight d) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℝ, 1≤M → ∀ y : Ratios d, ∀ rev : Bool, ∀ t : ℝ,
      ‖theta y f M rev t‖ ≤ C*M^(4*d) ∧
      ‖theta y f M rev t - diagMean f M‖ ≤ C*M^(4*d) := by
  obtain ⟨C,c,v⟩ := arrayBound f
  refine ⟨C,c,?_⟩
  intro M h y rev t
  rw [centeredEq _ _ (by linarith)]
  exact ⟨v M h _ (fun z => by rw [ray,norm_phase];norm_num),v M h _ (centeredNorm _ _ _)⟩

#print axioms arrayBound
#print axioms thetaBound
end BoxCount
