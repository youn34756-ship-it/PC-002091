import RowVariation

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def heightTest (N β s : ℝ) := latticeMax N s ^ β

theorem powerLip {N β : ℝ} (hn : 1≤N) (h : 1≤β) (g : β≤2)
    {x y : ℝ} (u : x ∈ Set.Ioc 0 N) (v : y ∈ Set.Ioc 0 N) :
    |x^β-y^β| ≤ 2*N*|x-y| := by
  have z : 0≤β-1 := by linarith
  have f (t : ℝ) (ht : t ∈ Set.Ioc 0 N) :
      HasDerivWithinAt (fun s : ℝ => s^β) (β*t^(β-1)) (Set.Ioc 0 N) t :=
    (Real.hasDerivAt_rpow_const (.inl ht.1.ne')).hasDerivWithinAt
  have p (t : ℝ) (ht : t ∈ Set.Ioc 0 N) : ‖β*t^(β-1)‖ ≤ 2*N := by
    have r : t^(β-1)≤N :=
      (Real.rpow_le_rpow ht.1.le ht.2 z).trans (by
        simpa using Real.rpow_le_rpow_of_exponent_le hn (show β-1≤1 by linarith))
    have a : 0<β := by linarith
    have b := ht.1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    gcongr
  simpa only [Real.norm_eq_abs] using (convex_Ioc (0:ℝ) N).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=fun t => β*t^(β-1)) f p v u

theorem heightLip {N β : ℝ} (hn : 1≤N) (h : 1≤β) (g : β≤2) (s t : ℝ) :
    |heightTest N β s-heightTest N β t| ≤ 2*N^4*|s-t| := by
  have p : 0<N := by linarith
  apply (powerLip hn h g (unitBounds hn s) (unitBounds hn t)).trans
  apply le_trans (mul_le_mul_of_nonneg_left (maxVariation p s t) (by positivity : 0≤2*N))
  exact le_of_eq (by ring)

theorem maxContinuous {N : ℝ} (h : 0<N) : Continuous (latticeMax N) := by
  have u : LipschitzWith ⟨N^3,by positivity⟩ (latticeMax N) :=
    .of_dist_le_mul (by intro x y;rw [Real.dist_eq,Real.dist_eq];exact maxVariation h x y)
  exact u.continuous

theorem heightBasic {N β : ℝ} (hn : 1≤N) (h : 1≤β) (g : β≤2) :
    Continuous (heightTest N β) ∧ Function.Periodic (heightTest N β) 1 ∧
      ∀ s, 0<heightTest N β s ∧ heightTest N β s≤N^2 := by
  have p : 0<N := by linarith
  refine ⟨(maxContinuous p).rpow_const (fun x => .inl (unitBounds hn x).1.ne'),?_,?_⟩
  · intro x;unfold heightTest;rw [maxPeriod p x]
  · intro s
    have ⟨a,b⟩ := unitBounds hn s
    exact ⟨Real.rpow_pos_of_pos a _,(Real.rpow_le_rpow a.le b (by linarith : 0≤β)).trans
      (by simpa using Real.rpow_le_rpow_of_exponent_le hn g)⟩

#print axioms powerLip
#print axioms heightLip
#print axioms maxContinuous
#print axioms heightBasic
end BoxCount
