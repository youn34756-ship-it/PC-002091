import TwoRanges

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {A B a b : ℝ} {F : Factors (n+1)} {g : ℝ → ℂ}


def excessive (F : Factors (n+1)) (g : ℝ → ℂ) (a h : ℝ) (m : ℕ) (T : ℝ) :=
  {x : Ratios (n+1) | T≤earlyScore F g a 1 x ∨
    ∃ j : ℕ, j≤2^m ∧ T≤‖deviation F g 1 (1+j*h) x‖}

theorem excessiveBound (k : ∀ i, Controlled B (F i)) (z : Controlled B g)
    (ha : a≤1) {T : ℝ} (ht : 0<T) (A h : ℝ) (m : ℕ) :
    (ratioLaw A (n+1)).real (excessive F g a h m T) ≤
      earlyAverage F g a 1 A / T +
      (∫ x, prefixCost F g h m 1 x ∂ratioLaw A (n+1)) / T^2 := by
  have l := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun x => show 0≤earlyScore F g a 1 x from
      intervalIntegral.integral_nonneg ha (fun _ _ => norm_nonneg _)))
    (lawInt (earlyCont k z a 1) A) T
  have r := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun x => show 0≤prefixCost F g h m 1 x from
      mul_nonneg (by positivity) (treePositive _ _ _ _ _ _)))
    (lawInt (prefixCont k z h m 1) A) (T^2)
  apply le_trans _ (add_le_add ((le_div_iff₀' ht).mpr l)
    ((le_div_iff₀' (by positivity : 0<T^2)).mpr r))
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  rintro x (s|⟨j,hj,q⟩)
  · exact Or.inl s
  · exact Or.inr ((pow_le_pow_left₀ ht.le q 2).trans (gridPrefix k z h m 1 x j hj))

theorem tailEstimate (hn : 2≤n) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℝ, 1≤N → ∀ (F : Factors (n+1)) (g : ℝ → ℂ), validProduct N F g →
      ∀ a h T : ℝ, 0<a → a≤1 → 0≤h → 0<T → ∀ m : ℕ,
      (ratioLaw A (n+1)).real (excessive F g a h m T) ≤
        Real.sqrt (C*N^((1:ℝ)/250)*(1/a)^n) / T +
        (m+1:ℝ)^2*(2^m*h)*(C*N^((1:ℝ)/250)) / T^2 := by
  obtain ⟨C,c,r⟩ := twoRanges hn hA
  refine ⟨C,c,?_⟩
  intro N hN F g v a h T ha ha' hh ht m
  obtain ⟨B,_,_,d⟩ := (commonControl (show 0<n+2 by omega)).choose_spec.2 N hN
  obtain ⟨u,_,p⟩ := r N hN F g v
  apply (excessiveBound (fun i => d _ (v.1 i)) (d _ v.2) ha' ht A h m).trans
  have e := (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
    (Real.sqrt_le_sqrt (u a ha ha')))
  exact add_le_add (div_le_div_of_nonneg_right e ht.le)
    (div_le_div_of_nonneg_right (p h hh m) (sq_nonneg _))

#print axioms excessiveBound
#print axioms tailEstimate
end BoxCount
