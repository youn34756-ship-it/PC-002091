import HeightMoments

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem coeffShift {f : ℝ → ℂ} (p : Function.Periodic f 1)
    {n : ℤ} (hn : n≠0) :
    let d := 1/2/(-(n:ℝ))
    (∫ x in (0:ℝ)..1, wave (-n) x*f (x+d)) = -coefficient f n := by
  let d : ℝ := 1/2/(-(n:ℝ))
  let g (x : ℝ) := wave (-n) x*f x
  have gp : Function.Periodic g 1 := by intro x;unfold g;rw [period_wave,p x]
  have eq (x : ℝ) : wave (-n) x*f (x+d) = -g (x+d) := by
    have h : wave (-n) (x+d) = -wave (-n) x := by
      unfold wave d
      rw [AddCircle.coe_add]
      simpa only [Int.cast_neg] using fourier_add_half_inv_index (neg_ne_zero.mpr hn)
        (by norm_num : (0:ℝ)<1) (x : AddCircle (1:ℝ))
    unfold g
    rw [h,neg_mul,neg_neg]
  change (∫ x in (0:ℝ)..1, wave (-n) x*f (x+d)) = _
  simp_rw [eq]
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_add_right,zero_add,
    add_comm (1:ℝ) d,gp.intervalIntegral_add_eq d 0,zero_add,coefficient_formula]

theorem coeffDecay {f : ℝ → ℂ} (p : Function.Periodic f 1) (c : Continuous f)
    {A : ℝ} (lip : ∀ s t, ‖f s-f t‖≤A*|s-t|) {n : ℤ} (hn : n≠0) :
    ‖coefficient f n‖ ≤ A/(4*(n.natAbs:ℝ)) := by
  let d : ℝ := 1/2/(-(n:ℝ))
  have b : (0:ℝ)<n.natAbs := by exact_mod_cast (show 0<n.natAbs by omega)
  have t : |d|=(1/2)/(n.natAbs:ℝ) := by
    unfold d
    rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/2),←Int.cast_abs,←Int.natCast_natAbs,
      Int.cast_natCast]
  have eq : (∫ x in (0:ℝ)..1, wave (-n) x*f x-wave (-n) x*f (x+d)) =
      (2:ℂ)*coefficient f n := by
    rw [intervalIntegral.integral_sub (f:=fun x => wave (-n) x*f x) (g:=fun x => wave (-n) x*f (x+d))
      (by apply Continuous.intervalIntegrable;exact (wave_cont _).mul c)
      (by apply Continuous.intervalIntegrable;exact (wave_cont _).mul (c.comp (continuous_id.add continuous_const))),
      show (∫ x in (0:ℝ)..1, wave (-n) x*f (x+d))=_ from coeffShift p hn,←coefficient_formula]
    ring
  have k : ‖(2:ℂ)*coefficient f n‖≤A*|d| * |(1:ℝ)-0| := by
    rw [←eq]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x _
    rw [←mul_sub,norm_mul,norm_wave,one_mul]
    simpa using lip x (x+d)
  rw [t,norm_mul,Complex.norm_ofNat] at k
  rw [sub_zero,abs_one,mul_one] at k
  field_simp at k ⊢
  linarith

#print axioms coeffShift
#print axioms coeffDecay
end BoxCount
