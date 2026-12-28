import WaveShift

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem diffEnergy {f : ℝ → ℂ} (c : Continuous f)
    {A : ℝ} (lip : ∀ s t, ‖f s-f t‖≤A*|s-t|) {d : ℝ} (hd : 0<d) (S : Finset ℤ) :
    ∑ n ∈ S, ‖coefficient (fun x => f (x+d)-f x) n‖^2 ≤ (A*d)^2 := by
  let g (x : ℝ) := f (x+d)-f x
  have ct : Continuous g := (c.comp (continuous_id.add continuous_const)).sub c
  have b (x : ℝ) : ‖g x‖≤A*d := by
    simpa [g,abs_of_pos hd] using lip (x+d) x
  have m : MemLp g 2 (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    MemLp.of_bound ct.aestronglyMeasurable _ (ae_of_all _ b)
  have p := hasSum_sq_fourierCoeffOn (by norm_num : (0:ℝ)<1) m
  simp only [sub_zero,inv_one,one_smul] at p
  apply (sum_le_hasSum S (fun n _ => sq_nonneg _) p).trans
  have a : Continuous (fun x => ‖g x‖^2) := ct.norm.pow 2
  apply (intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    (a.intervalIntegrable 0 1) (intervalIntegrable_const (c:=(A*d)^2)) (fun x _ =>
      pow_le_pow_left₀ (norm_nonneg _) (b x) 2)).trans
  simp

theorem spectrumEnergy {f : ℝ → ℂ} (p : Function.Periodic f 1) (c : Continuous f)
    {A : ℝ} (lip : ∀ s t, ‖f s-f t‖≤A*|s-t|) (S : Finset ℤ) :
    ∑ n ∈ S, ((n:ℝ)*‖coefficient f n‖)^2 ≤ A^2 := by
  let M := S.sup Int.natAbs
  let d := (1:ℝ)/(2*((M:ℝ)+1))
  have hd : 0<d := by unfold d;positivity
  apply le_of_mul_le_mul_right _ (show 0<d^2 by positivity)
  rw [←mul_pow,sum_mul]
  apply le_trans _ (diffEnergy c lip hd S)
  apply sum_le_sum
  intro n hn
  rw [diffFormula p c d n,norm_mul,wave_phase,mul_pow,mul_pow]
  have z : |(n:ℝ)*d|≤1/2 := by
    have v : (n.natAbs:ℝ)≤M := by exact_mod_cast (show n.natAbs≤M from le_sup hn)
    rw [abs_mul,abs_of_pos hd,←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
    unfold d;field_simp;linarith
  have e := phase_lower z
  have y : |(n:ℝ)*d|^2≤‖phase (n*d)-1‖^2 :=
    pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg ((n:ℝ)*d)]) _
  rw [sq_abs,mul_pow] at y
  convert mul_le_mul_of_nonneg_right y (sq_nonneg ‖coefficient f n‖) using 1;ring

#print axioms diffEnergy
#print axioms spectrumEnergy
end BoxCount
