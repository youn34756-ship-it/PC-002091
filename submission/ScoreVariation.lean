import Sensitivity

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {A B a b : ℝ} {F : Factors n} {g : ℝ → ℂ}


theorem bothVariations {N U r : ℝ} {x y : Ratios n} {δ : ℝ}
    (k : ∀ i, profile N δ B (F i)) (z : profile N δ B g)
    (hr : 0≤r) (ha : 0≤a) (h : a≤b) (hb : b≤U) (d : ∀ i, |x i-y i|≤r) :
    |earlyScore F g a b x - earlyScore F g a b y|≤variation n N U r*U ∧
    |‖deviation F g a b x‖-‖deviation F g a b y‖|≤variation n N U r*U := by
  have hu : 0≤U := ha.trans (h.trans hb)
  have l : |b-a|≤U := by rw [abs_of_nonneg (by linarith : 0≤b-a)];linarith
  have v : 0≤variation n N U r := by unfold variation;positivity
  have c (w : Ratios n) := product_fixed (fun i => (k i).1) z.1 w
  have e (t : ℝ) (ht : t ∈ Set.uIoc a b) :
      ‖testProduct F g t x-testProduct F g t y‖≤variation n N U r := by
    rw [Set.uIoc_of_le h] at ht
    apply productVariation k z hr _ d
    rw [abs_of_nonneg (ha.trans ht.1.le)]
    exact ht.2.trans hb
  constructor
  · rw [earlyScore,earlyScore,←Real.norm_eq_abs,←intervalIntegral.integral_sub
      ((c x).norm.intervalIntegrable _ _) ((c y).norm.intervalIntegrable _ _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left l v)
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Real.norm_eq_abs]
    exact (abs_norm_sub_norm_le _ _).trans (e t ht)
  · apply (abs_norm_sub_norm_le _ _).trans
    rw [deviation,deviation,sub_sub_sub_cancel_right,←intervalIntegral.integral_sub
      ((c x).intervalIntegrable _ _) ((c y).intervalIntegrable _ _)]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const e).trans
      (mul_le_mul_of_nonneg_left l v)

theorem uniformProfile {δ : ℝ} (p : 0<δ) (u : δ≤1/4) :
    ∃ C : ℝ, ∀ N : ℝ, 1≤N → ∀ f, testFunction N δ f → profile N δ C f := by
  obtain ⟨C,_,k⟩ := testProfile p u
  refine ⟨C,?_⟩
  intro N h f t
  rcases t with w|⟨a,g,rfl⟩
  · exact k N h f w
  · exact profileReverse (k N h a g)

#print axioms bothVariations
#print axioms uniformProfile
end BoxCount
