import PolyEstimate
import SeriesImports

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def window (M : ℕ) := Icc (-(M:ℤ)) (M:ℤ)

def rootWeight (n : ℤ) := (Real.sqrt (n.natAbs:ℝ))⁻¹

theorem rootWeight_sq (n : ℤ) : (rootWeight n)^2=(n.natAbs:ℝ)⁻¹ := by
  rw [rootWeight,inv_pow,Real.sq_sqrt (by positivity)]

theorem harmonicCost (M : ℕ) :
    ∑ n ∈ window M, (rootWeight n)^2 ≤ 2*(1+Real.log M) := by
  have eq : window M = ((Icc 0 M).image (fun n : ℕ => (n:ℤ))) ∪
      ((Icc 0 M).image (fun n : ℕ => -(n:ℤ))) := by
    ext n;simp only [window,mem_union,mem_image,mem_Icc]
    constructor
    · intro h
      by_cases u : 0≤n
      · exact .inl ⟨n.toNat,by omega,by omega⟩
      · exact .inr ⟨(-n).toNat,by omega,by omega⟩
    · rintro (⟨i,g,e⟩|⟨i,g,e⟩) <;> omega
  have sumH : ∑ i ∈ Icc 0 M, (i:ℝ)⁻¹ ≤ 1+Real.log M := by
    have a := harmonic_le_one_add_log M
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at a
    rw [←add_sum_erase _ _ (left_mem_Icc.mpr (Nat.zero_le M))]
    have u : (Icc 0 M).erase 0=Icc 1 M := by ext i;simp;omega
    simpa only [u,Nat.cast_zero,inv_zero,zero_add] using a
  rw [eq,two_mul]
  refine le_trans (le_add_of_nonneg_right (sum_nonneg (s :=
    ((Icc 0 M).image (fun n : ℕ => (n:ℤ))) ∩ ((Icc 0 M).image (fun n : ℕ => -(n:ℤ))))
    (fun i _ => sq_nonneg (rootWeight i)))) ?_
  rw [sum_union_inter]
  rw [sum_image (by intro i _ j _ e;simpa using e),
    sum_image (by intro i _ j _ e;simpa using e)]
  simp only [rootWeight_sq,Int.natAbs_neg,Int.natAbs_natCast]
  exact add_le_add sumH sumH

theorem weightedEstimate (M : ℕ) {f : ℝ → ℂ}
    (mem : MemLp f 2 (volume.restrict (Set.Ioc (0:ℝ) 1))) :
    (∑ n ∈ window M, ‖coefficient f n‖*rootWeight n)^2 ≤
      (∫ x in (0:ℝ)..1, ‖f x‖^2) * (2*(1+Real.log M)) := by
  have b := hasSum_sq_fourierCoeffOn (by norm_num : (0:ℝ)<1) mem
  simp only [sub_zero,inv_one,one_smul] at b
  have c : ∑ n ∈ window M, ‖coefficient f n‖^2 ≤ ∫ x in (0:ℝ)..1, ‖f x‖^2 :=
    sum_le_hasSum _ (fun n _ => sq_nonneg _) b
  apply (sum_mul_sq_le_sq_mul_sq (window M) (fun n => ‖coefficient f n‖) rootWeight).trans
  exact mul_le_mul c (harmonicCost M) (by positivity) (le_trans (by positivity) c)

#print axioms rootWeight_sq
#print axioms harmonicCost
#print axioms weightedEstimate
end BoxCount
