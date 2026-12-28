import DifferenceEstimates

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d R k : ℕ} {M N δ : ℝ}


def direction (i : Fin d) (b : ModePair) : Site d := fun j => if j=i then b else 0

theorem unitDirection (i : Fin d) {b : ModePair} (hb : b∈squarePairs 1) :
    direction i b ∈ sites d 1 := by
  apply siteMem.mpr
  intro j
  unfold direction
  split
  · exact hb
  · norm_num [squarePairs]

theorem charDirection (v : Site d) (i : Fin d) (b : ModePair) :
    kernel R v (direction i b)=pairChar R (v i) b := by
  rw [kernel,prod_eq_single i]
  · simp [direction]
  · intro j _ e
    simp [direction,e,pairChar,phase_zero]
  · simp

theorem axisMagnitude {j : ℤ} : j∈axis R ↔ |(j:ℝ)|≤R := by
  rw [axis,mem_Icc,abs_le]
  norm_cast

theorem largeAxis {j : ℤ} (p : 1≤N) (q : 0<δ) (r : δ≤1/4)
    (h : j∈axis (radius N δ)) (u : j∉axis ⌊N^(3*δ)⌋₊) :
    (N^δ)^2/(2*N) ≤ ‖phase ((j:ℝ)/(2*(radius N δ:ℝ)+1))-1‖ := by
  have a : 0<N := by linarith
  have b := axisMagnitude.mp h
  have v : (N^δ)^3 ≤ |(j:ℝ)| := by
    have w : ⌊N^(3*δ)⌋₊ < j.natAbs := by unfold axis at u;rw [mem_Icc] at u;omega
    have z := (Nat.floor_lt (by positivity : 0≤N^(3*δ))).mp w
    rw [mul_comm (3:ℝ),show (3:ℝ)=↑(3:ℕ) by norm_num,Real.rpow_mul_natCast a.le] at z
    simpa only [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast] using z.le
  have w := (radiusBounds p q r).2.2.2.2.1
  have z : |(j:ℝ)/(2*(radius N δ:ℝ)+1)|≤1/2 := by
    rw [abs_div,abs_of_pos (by positivity : 0<2*(radius N δ:ℝ)+1),
      div_le_iff₀ (by positivity)]
    linarith
  apply le_trans _ (phase_lower z)
  rw [abs_div,abs_of_pos (by positivity : 0<2*(radius N δ:ℝ)+1),
    ←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left w (sq_nonneg (N^δ)),
    mul_le_mul_of_nonneg_left v a.le,show 0≤N*(N^δ)^3 by positivity]

theorem largeDirection {n : ℕ} (h : 1≤N) {v : Site d}
    (o : v∈sites d (radius N (smallExponent (n+2)))) (w : v∉sites d (freqLimit n N)) :
    ∃ u ∈ sites d 1, (N^smallExponent (n+2))^2/(2*N) ≤
      ‖kernel (radius N (smallExponent (n+2))) v u-1‖ := by
  have q : 0<smallExponent (n+2) := by unfold smallExponent;positivity
  have r : smallExponent (n+2)≤1/4 := by
      unfold smallExponent
      apply one_div_le_one_div_of_le (by norm_num)
      push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [siteMem] at w
  obtain ⟨i,e⟩ := not_forall.mp w
  have t := mem_product.mp (siteMem.mp o i)
  rw [squarePairs,mem_product] at e
  by_cases b : (v i).1∈axis (freqLimit n N)
  · refine ⟨direction i (0,1),unitDirection _ (by norm_num [squarePairs]),?_⟩
    rw [charDirection]
    simpa [pairChar] using largeAxis h q r t.2 (fun g => e ⟨b,g⟩)
  · refine ⟨direction i (1,0),unitDirection _ (by norm_num [squarePairs]),?_⟩
    rw [charDirection]
    simpa [pairChar] using largeAxis h q r t.1 b

#print axioms unitDirection
#print axioms charDirection
#print axioms axisMagnitude
#print axioms largeAxis
#print axioms largeDirection
end BoxCount
