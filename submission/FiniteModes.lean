import CenteredModes

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def blockSum (f g : ℝ → ℂ) (a b : ℝ) (S : Finset ℤ) (r : ℝ) :=
  ∑ n ∈ S, mode f n*spectral g a b (n*r)

def blockCost (f g : ℝ → ℂ) (a b : ℝ) (n : ℤ) (r : ℝ) :=
  ‖mode f n‖/rootWeight n * ‖spectral g a b (n*r)‖^2

theorem root_nonneg (n : ℤ) : 0≤rootWeight n := by unfold rootWeight;positivity

theorem root_pos {n : ℤ} (hn : n≠0) : 0<rootWeight n := by
  have v : 0<n.natAbs := by omega
  unfold rootWeight;positivity

theorem blockCS (f g : ℝ → ℂ) (a b : ℝ) (S : Finset ℤ) (r : ℝ) :
    ‖blockSum f g a b S r‖^2 ≤
      (∑ n ∈ S, weightedTerm f n) * ∑ n ∈ S, blockCost f g a b n r := by
  let X (n : ℤ) := ‖mode f n‖*rootWeight n
  let Y (n : ℤ) := blockCost f g a b n r
  have x (n : ℤ) : 0≤X n := mul_nonneg (norm_nonneg _) (root_nonneg _)
  have y (n : ℤ) : 0≤Y n :=
    mul_nonneg (div_nonneg (norm_nonneg _) (root_nonneg _)) (sq_nonneg _)
  have v (n : ℤ) : ‖mode f n*spectral g a b (n*r)‖=Real.sqrt (X n)*Real.sqrt (Y n) := by
    rw [←Real.sqrt_mul (x n),←Real.sqrt_sq (norm_nonneg _)]
    congr 1
    unfold X Y blockCost
    rw [norm_mul,mul_pow]
    by_cases e : n=0
    · simp [e,mode]
    field_simp [(root_pos e).ne']
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp_rw [v]
  apply (sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (X i)) (fun i => Real.sqrt (Y i))).trans
  simp only [Real.sq_sqrt (x _),Real.sq_sqrt (y _)]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun i _ => y i))
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (mode_le f i) (root_nonneg _))

theorem costIntegral {a b : ℝ} (h : a<b) (f : ℝ → ℂ) {g : ℝ → ℂ} (hg : Continuous g)
    {A : ℝ} (hA : 0≤A) (n : ℤ) :
    (∫ r in (0:ℝ)..A, blockCost f g a b n r) ≤
      weightedTerm f n * ∫ t in a..b, ‖g t‖^2 := by
  by_cases e : n=0
  · simp [e,weightedTerm,rootWeight,blockCost,mode]
  have t := root_pos e
  unfold blockCost weightedTerm
  rw [intervalIntegral.integral_const_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (dilateEnergy h hg hA e)
    (show 0≤‖mode f n‖/rootWeight n by positivity))
  rw [mode,ite_eq_right e]
  exact le_of_eq (by field_simp)

theorem blockContinuous (f : ℝ → ℂ) {g : ℝ → ℂ} (hg : Continuous g) (a b : ℝ)
    (S : Finset ℤ) : Continuous (blockSum f g a b S) :=
  continuous_finsetSum _ (fun _ _ => continuous_const.mul
    ((spectral_cont hg a b).comp (continuous_const.mul continuous_id)))

theorem blockIntegral {a b : ℝ} (h : a<b) (f : ℝ → ℂ) {g : ℝ → ℂ} (hg : Continuous g)
    {A : ℝ} (hA : 0≤A) (S : Finset ℤ) :
    (∫ r in (0:ℝ)..A, ‖blockSum f g a b S r‖^2) ≤
      (∑ n ∈ S, weightedTerm f n)^2 * ∫ t in a..b, ‖g t‖^2 := by
  have w (n : ℤ) : Continuous (blockCost f g a b n) :=
    continuous_const.mul (((spectral_cont hg a b).comp (continuous_const.mul continuous_id)).norm.pow _)
  have k := (blockContinuous f hg a b S).norm.pow 2
  have c : Continuous (fun r => (∑ n ∈ S, weightedTerm f n) * ∑ n ∈ S, blockCost f g a b n r) :=
    continuous_const.mul (continuous_finsetSum _ (fun i _ => w i))
  apply (intervalIntegral.integral_mono_on hA (k.intervalIntegrable _ _)
    (c.intervalIntegrable _ _) (fun x _ => blockCS _ _ _ _ _ x)).trans
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum
    (f:=blockCost f g a b) (fun i _ => (w i).intervalIntegrable _ _),sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg (fun n _ => term_pos f n))
  rw [sum_mul]
  exact sum_le_sum fun n _ => costIntegral h f hg hA n

#print axioms root_nonneg
#print axioms root_pos
#print axioms blockCS
#print axioms costIntegral
#print axioms blockContinuous
#print axioms blockIntegral
end BoxCount
