import SignSlice

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d : ℕ} {M : ℝ}


def liftPoint (u : Points d) : Plane d := fun i => u i

theorem sliceNorm (i : Fin (d+1)) (σ : Sign (d+1)) (u : Points d) (M : ℝ) :
    ‖M⁻¹ • liftPoint u‖ ≤ ‖atScale M (signSite σ (embedZero i u))‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  apply le_trans _ (norm_le_pi_norm _ (i.succAbove j))
  simp only [atScale,Pi.smul_apply,Prod.norm_def,Prod.smul_fst,liftSite,signSite,embedZero,
    Fin.insertNth_apply_succAbove,liftPoint]
  exact le_max_left _ _

theorem overlapSlices (f : Weight (d+1)) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℝ, 1≤M → ∀ σ : Sign (d+1), ∀ i,
      (∑' u, slice f M σ i u) ≤ C*M^d := by
  let a := decayOrder (Plane d)
  let Z := ∫ x : Plane d, envelope x
  have z : 0≤Z := integral_nonneg fun x => by unfold envelope;positivity
  obtain ⟨A,p,v⟩ := weightDecay f a
  refine ⟨1 + A*2^a*Z,by positivity,?_⟩
  intro M h σ i
  have m : 0<M := by linarith
  have e := gridEnvelope (piTiles scalarTiles d) h 0
  simp only [add_zero,Module.finrank_pi,Fintype.card_fin] at e
  rw [sliceSum]
  have w (u : Points d) : ‖signValue f M σ (embedZero i u)‖ ≤
      A * envelope (M⁻¹ • (piTiles scalarTiles d).lift u) := by
    rw [envelope,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    apply le_trans _ (v (atScale M (signSite σ (embedZero i u))))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_right (sliceNorm i σ u M) _) a)
      (norm_nonneg _)
  have b := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) w (e.1.mul_left A)
  apply (b.tsum_le_tsum w (e.1.mul_left A)).trans
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left e.2 p.le).trans
  change A*(2^a*M^d*Z) ≤ _
  linarith only [pow_pos m d]

theorem tagBound (f : Weight (d+1)) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℝ, 1≤M → ∀ σ : Sign (d+1),
      ‖(∑' u, tagged f M σ u) - (∑' u, signValue f M σ u)‖ ≤ C*M^d := by
  obtain ⟨C,p,v⟩ := overlapSlices f
  refine ⟨((d:ℝ)+1)*C,by positivity,?_⟩
  intro M h σ
  apply (totalTagError f (by linarith : 0<M) σ).trans
  apply (sum_le_sum (fun i _ => v M h σ i)).trans
  simp [mul_assoc]

#print axioms sliceNorm
#print axioms overlapSlices
#print axioms tagBound
end BoxCount
