import SampledTransform

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem tileSum {f : ℝ → ℝ} (c : Continuous f) (u d : ℝ) (K : ℕ) :
    (∫ x in u..u+d, ∑ j ∈ range K, f (x+j*d)) =
      (∫ x in u..u+K*d, f x) := by
  let a (j : ℕ) := u+j*d
  have e : a 0=u := by simp [a]
  rw [intervalIntegral.integral_finsetSum (f:=fun (j : ℕ) x => f (x+j*d))
    (fun _ _ => (c.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)]
  have t := intervalIntegral.sum_integral_adjacent_intervals (a:=a) (n:=K)
    (μ:=volume) (fun i _ => c.intervalIntegrable _ _)
  rw [e] at t
  apply Eq.trans _ t
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_comp_add_right]
  unfold a
  rw [Nat.cast_succ,add_mul,one_mul,add_assoc u d,add_comm d]

theorem spectralEnergy {a b : ℝ} (h : a<b) {g : ℝ → ℂ} (hg : Continuous g)
    {u v : ℝ} (l : u≤v) :
    (∫ y in u..v, ‖spectral g a b y‖^2) ≤ ∫ t in a..b, ‖g t‖^2 := by
  let f (y : ℝ) := ‖spectral g a b y‖^2
  have c : Continuous f := (spectral_cont hg _ _).norm.pow _
  let d := (b-a)⁻¹
  have p : 0<b-a := by linarith
  have pd : 0<d := by unfold d;positivity
  let K := ⌈(v-u)*(b-a)⌉₊
  have bnd : v≤u+K*d := by
    rw [←sub_le_iff_le_add',show (K:ℝ)*d=(K:ℝ)/(b-a) by rfl,le_div_iff₀ p]
    exact Nat.le_ceil _
  apply (intervalIntegral.integral_mono_interval le_rfl l bnd (f:=f)
    (ae_of_all _ (fun x => sq_nonneg _)) (c.intervalIntegrable _ _)).trans
  rw [←tileSum c]
  have w : Continuous (fun y => ∑ j ∈ range K, f (y+j*d)) :=
    continuous_finsetSum _ (fun j _ => c.comp (continuous_id.add continuous_const))
  apply (intervalIntegral.integral_mono_on (show u≤u+d by linarith)
    (w.intervalIntegrable _ _) (intervalIntegrable_const (c:=(b-a)*(∫ t in a..b, ‖g t‖^2)))
    (fun y _ => by simpa only [f,d,div_eq_mul_inv] using sampleEnergy h hg y K)).trans
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left]
  unfold d
  rw [←mul_assoc,inv_mul_cancel₀ p.ne',one_mul]

theorem dilateEnergy {a b : ℝ} (h : a<b) {g : ℝ → ℂ} (hg : Continuous g)
    {A : ℝ} (hA : 0≤A) {n : ℤ} (hn : n≠0) :
    (∫ y in (0:ℝ)..A, ‖spectral g a b (n*y)‖^2) ≤
    rootWeight n ^2 * ∫ t in a..b, ‖g t‖^2 := by
  have ne : (n:ℝ)≠0 := by exact_mod_cast hn
  rw [intervalIntegral.integral_comp_mul_left (fun t => ‖spectral g a b t‖^2) ne,
    mul_zero,smul_eq_mul,rootWeight_sq,←Int.cast_natCast (R:=ℝ) n.natAbs,
    Int.natCast_natAbs,Int.cast_abs]
  rcases lt_or_gt_of_ne ne with u|u
  · rw [abs_of_neg u,inv_neg,intervalIntegral.integral_symm,neg_mul,←mul_neg]
    exact mul_le_mul_of_nonpos_left
      (by linarith [spectralEnergy h hg (mul_nonpos_of_nonpos_of_nonneg u.le hA)])
      (inv_nonpos.mpr u.le)
  rw [abs_of_pos u]
  exact mul_le_mul_of_nonneg_left (spectralEnergy h hg (mul_nonneg u.le hA)) (by positivity)

#print axioms tileSum
#print axioms spectralEnergy
#print axioms dilateEnergy
end BoxCount
