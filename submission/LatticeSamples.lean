import SchwartzDifferences

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

abbrev Space (d : ℕ) := Fin d → ℝ × ℝ
abbrev Weight (d : ℕ) := SchwartzMap (Space d) ℂ

variable {d R k : ℕ} {M N δ : ℝ}


def liftSite (z : Site d) : Space d := fun i => ((z i).1,(z i).2)
def atScale (M : ℝ) (z : Site d) := M⁻¹ • liftSite z
def sample (f : Weight d) (M : ℝ) (z : Site d) := f (atScale M z)

theorem liftAdd (z y : Site d) : liftSite (z+y) = liftSite z+liftSite y := by
  funext i
  simp [liftSite]

theorem sampleNorm {z : Site d} (h : z ∈ sites d R) : ‖liftSite z‖ ≤ R := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have u := siteMem.mp h i
  simp only [squarePairs,mem_product,mem_Icc] at u
  simp only [liftSite,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
  exact_mod_cast u

theorem insideSample {z : Site d} (h : ‖liftSite z‖≤R) : z ∈ sites d R := by
  apply siteMem.mpr
  intro i
  have u := (norm_le_pi_norm (liftSite z) i).trans h
  simp only [liftSite,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le] at u
  simp only [squarePairs,mem_product,mem_Icc]
  exact_mod_cast u

theorem scaleSize (h : 0<M) (z : Site d) :
    ‖atScale M z‖ = ‖liftSite z‖/M := by
  rw [atScale,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_eq_inv_mul]

theorem sampleDelta (f : Weight d) (M : ℝ) (u z : Site d) (k : ℕ) :
    delta u (sample f M) k z=delta (atScale M u) f k (atScale M z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [delta,delta,ih,ih]
    simp only [atScale,liftAdd,smul_add]

theorem sampleSmooth (f : Weight d) (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℝ, 0<M → ∀ u ∈ sites d 1, ∀ z,
      ‖delta u (sample f M) k z‖ ≤ C*(1/M)^k := by
  obtain ⟨C,c,b⟩ := differenceBound k f
  refine ⟨C,c,?_⟩
  intro M h u hu z
  rw [sampleDelta]
  apply (b _ _).trans
  rw [scaleSize h]
  have t : ‖liftSite u‖ ≤ 1 := by simpa using sampleNorm hu
  gcongr

theorem sampleTail (f : Weight d) (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℝ, 0<M → ∀ z,
      ‖sample f M z‖*‖liftSite z‖^k ≤ C*M^k := by
  obtain ⟨C,c,b⟩ := schwartzDecay f k
  refine ⟨C,c,?_⟩
  intro M h z
  have t := b (atScale M z)
  rw [scaleSize h,div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)] at t
  exact t

#print axioms liftAdd
#print axioms sampleNorm
#print axioms insideSample
#print axioms scaleSize
#print axioms sampleDelta
#print axioms sampleSmooth
#print axioms sampleTail
end BoxCount
