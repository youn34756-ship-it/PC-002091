import OscillatoryDecay

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem secondPowerInt {f : ℝ → ℂ} (c : Continuous f) {A : ℝ}
    (a : ∀ s : ℝ, 1≤|s| → ‖f s‖ * |s|^2 ≤ A) : Integrable f := by
  have aux (g : ℝ → ℂ) (b : Continuous g) (u : ∀ s : ℝ, 1<s → ‖g s‖ * s^2 ≤ A) :
      IntegrableOn g (Set.Ioi 1) := by
    apply ((integrableOn_Ioi_rpow_of_lt (a:=-(2:ℝ)) (by norm_num)
      (show (0:ℝ)<1 by norm_num)).const_mul A).mono' b.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 1<s at hs
    have p : 0<s := by linarith
    rw [Real.rpow_neg p.le,Real.rpow_two,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact u s hs
  have r := aux f c (fun s h => by simpa [abs_of_pos (by linarith : 0<s)] using a s (h.le.trans (le_abs_self _)))
  have l := aux (fun s => f (-s)) (c.comp continuous_neg)
    (fun s h => by simpa [abs_of_pos (by linarith : 0<s)] using a (-s) (by rw [abs_neg];exact h.le.trans (le_abs_self _)))
  have v : IntegrableOn f (Set.Iio (-1)) := by
    simpa using l.comp_neg
  apply integrableOn_univ.mp
  apply ((v.union (c.integrableOn_Icc (a:=-1) (b:=1))).union r).mono_set
  intro s _
  simp only [Set.mem_union,Set.mem_Ioi,Set.mem_Iio,Set.mem_Icc]
  rcases lt_or_ge s (-1) with h|h
  · exact Or.inl (Or.inl h)
  rcases le_or_gt s 1 with t|t
  · exact Or.inl (Or.inr ⟨h,t⟩)
  exact Or.inr t

#print axioms secondPowerInt
end BoxCount
