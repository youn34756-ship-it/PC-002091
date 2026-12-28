import CorrelationEnvelope

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d : ℕ} {y : Ratios d}

theorem oscillatoryDecay [NeZero d] (p : ∀ i, 0<y i) (f : Weight d) :
    ∃ C : ℝ, 0<C ∧ ∀ s : ℝ, s≠0 → ‖oscillatory y f s‖^2 * |s|^(d+d) ≤ C := by
  obtain ⟨i,_,h⟩ := exists_min_image univ y univ_nonempty
  obtain ⟨A,a,w⟩ := correlationEnvelope (p i) (fun j => h j (mem_univ _)) f
  let Z := ∫ v : Space d, envelope v
  have z : 0≤Z := integral_nonneg fun v => by unfold envelope;positivity
  refine ⟨1+A*Z,by positivity,?_⟩
  intro s u
  have t : Integrable (twist (boxQ y) s f) := by
    have e := zoomInt (boxQ y) s f (le_refl (1:ℝ))
    unfold zoom at e
    simpa using e
  obtain ⟨j,r⟩ := correlationIdentity _ t
  have v := (norm_integral_le_integral_norm _).trans
    (integral_mono j.norm (((envelopeInt (E:=Space d)).comp_smul u).const_mul A) (w s))
  rw [r,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),integral_const_mul,
    Measure.integral_comp_smul,spaceDimension,abs_inv,abs_pow,smul_eq_mul] at v
  apply (mul_le_mul_of_nonneg_right v (by positivity : 0≤|s|^(d+d))).trans
  change A*( (|s|^(d+d))⁻¹ * Z)*|s|^(d+d) ≤ _
  rw [mul_assoc A,mul_right_comm _ Z,inv_mul_cancel₀ (by positivity : |s|^(d+d)≠0),one_mul]
  exact le_add_of_nonneg_left zero_le_one

#print axioms oscillatoryDecay
end BoxCount
