import ThinDecoders

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem arithmeticHausdorff (n : ℕ) {s : ℝ} (p : 0≤s) (h : exceptionalOrder (n+1)<s) :
    Measure.hausdorffMeasure s {x : Ratios (n+1) | ¬arithmeticCondition x}=0 := by
  have u : ∀ᵐ x ∂(Measure.hausdorffMeasure s : Measure (Ratios (n+1))), rankAvoidance x := by
    apply ae_all_iff.mpr
    intro A
    rw [ae_iff];exact thinDecoder (rankDecoder n A) (by omega) p h
  rw [ae_iff] at u
  simp only [arithmeticIff]
  exact u

theorem arithmeticDimension (n : ℕ) :
    dimH {x : Ratios (n+1) | ¬arithmeticCondition x} ≤
      ENNReal.ofReal (exceptionalOrder (n+1)) := by
  apply dimH_le
  intro t h
  by_contra! e
  have j : exceptionalOrder (n+1)<(t:ℝ) := by
    by_contra! u
    have v := ENNReal.ofReal_le_ofReal u
    rw [ENNReal.ofReal_coe_nnreal] at v
    exact not_le_of_gt e v
  rw [arithmeticHausdorff n t.coe_nonneg j] at h
  exact ENNReal.zero_ne_top h

#print axioms arithmeticHausdorff
#print axioms arithmeticDimension
end BoxCount
