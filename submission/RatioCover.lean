import SurfaceSupport

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {D : ℕ}

def exceptionalOrder (D : ℕ) : ℝ := D-1/(block D:ℝ)

def hole (d : Decoder D) (k : ℕ) (i : Programs D k) : Set (RatioPoint D) :=
  match d k i with
  | none => ∅
  | some a => forbidden a

theorem holeDiam (d : Decoder D) (k : ℕ) (i : Programs D k) :
    Metric.ediam (hole d k i) ≤ ENNReal.ofReal (2/(2:ℝ)^k) := by
  unfold hole
  cases d k i with
  | none => simp
  | some a =>
    apply Metric.ediam_le_iff.mpr
    intro x hx y hy
    rw [edist_dist,dist_eq_norm]
    apply ENNReal.ofReal_le_ofReal
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    rw [Pi.sub_apply,Real.norm_eq_abs]
    have t : (2:ℝ)^k≤a.denominator := by exact_mod_cast a.lower
    have r : (1:ℝ)/a.denominator≤1/2^k :=
      one_div_le_one_div_of_le (by positivity) t
    have u := abs_lt.mp (lt_of_lt_of_le (hx j) r)
    have v := abs_lt.mp (lt_of_lt_of_le (hy j) r)
    rw [show (2:ℝ)/2^k=2*(1/2^k) by ring]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem holeCover (d : Decoder D) (m : ℕ) :
    {x | ¬restricted d x} ⊆ ⋃ j : Σ k : ℕ, Programs D (k+m), hole d (j.1+m) j.2 := by
  intro x hx
  change ¬restricted d x at hx
  unfold restricted at hx
  rw [eventually_atTop] at hx
  push Not at hx
  obtain ⟨k,u,i,a,e,h⟩ := hx m
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' u
  refine Set.mem_iUnion.mpr ⟨⟨t,i⟩,?_⟩
  simp only [hole,e]
  exact h

theorem geoRpow (p : 0<D) (s : ℝ) (k : ℕ) :
    (Fintype.card (Programs D k) : ℝ)*(2/(2:ℝ)^k)^s ≤
    2^((1:ℝ)+s)*(2^(exceptionalOrder D-s))^k := by
  have hc : (Fintype.card (Programs D k):ℝ) ≤ (2:ℝ)^(bitBudget D k+1) := by
    exact_mod_cast (show Fintype.card (Programs D k) ≤ 2^(bitBudget D k+1) by
      rw [cardPrograms];exact Nat.sub_le _ _)
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0≤(2/(2:ℝ)^k)^s)).trans
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),Real.div_rpow (by norm_num)
    (by positivity),←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_mul (by norm_num),
    ←Real.rpow_sub (by norm_num),←Real.rpow_add (by norm_num),←Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  unfold exceptionalOrder
  linarith [budget_div p k,show (1:ℝ)/(block D:ℝ)*k=k/(block D:ℝ) by ring]

#print axioms holeDiam
#print axioms holeCover
#print axioms geoRpow
end BoxCount
