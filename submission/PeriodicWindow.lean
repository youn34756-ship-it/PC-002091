import OneRatio

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem timeCS {a b : ℝ} (h : a<b) {g : ℝ → ℂ} (hg : Continuous g) :
    ‖∫ t in a..b, g t‖^2 ≤ (b-a)*(∫ t in a..b, ‖g t‖^2) := by
  let m := (∫ t in a..b, ‖g t‖)/(b-a)
  have u : 0<b-a := by linarith
  have q : 0≤∫ t in a..b, ‖g t‖^2-2*m*‖g t‖+m^2 :=
    intervalIntegral.integral_nonneg h.le (fun t _ => by nlinarith [sq_nonneg (‖g t‖-m)])
  have w : IntervalIntegrable (fun x => ‖g x‖^2) volume a b := (hg.norm.pow 2).intervalIntegrable (μ:=volume) a b
  have e : IntervalIntegrable (fun x => 2*m*‖g x‖) volume a b := (continuous_const.mul hg.norm : Continuous (fun t => 2*m*‖g t‖)).intervalIntegrable
    (μ:=volume) a b
  rw [intervalIntegral.integral_add (f:=fun t => ‖g t‖^2-2*m*‖g t‖) (w.sub e) intervalIntegrable_const,
    intervalIntegral.integral_sub w e,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at q
  apply (pow_le_pow_left₀ (norm_nonneg _) (intervalIntegral.norm_integral_le_integral_norm h.le) 2).trans
  have me : (∫ t in a..b, ‖g t‖)=m*(b-a) := (div_mul_cancel₀ _ u.ne').symm
  rw [me] at q ⊢
  linarith only [mul_nonneg u.le q]

def meanSquare (g : ℝ → ℂ) := ∫ t in (0:ℝ)..1, ‖g t‖^2

theorem meanBound {g : ℝ → ℂ} (c : Continuous g) :
    ‖coefficient g 0‖^2 ≤ meanSquare g := by
  rw [zeroCoeff];simpa only [sub_zero,one_mul,meanSquare] using
    timeCS (by norm_num : (0:ℝ)<1) c

theorem periodEnergy {a b : ℝ} (h : a≤b) {g : ℝ → ℂ}
    (p : Function.Periodic g 1) (c : Continuous g) :
    (∫ x in a..b, ‖g x‖^2) ≤ (b-a+1)*meanSquare g := by
  let f (x : ℝ) := ‖g x‖^2
  have k : Function.Periodic f 1 := fun t => by simp only [f,p t]
  have d : Continuous f := c.norm.pow _
  let n := ⌈b-a⌉₊
  have u : (n:ℝ)<b-a+1 := Nat.ceil_lt_add_one (by linarith)
  have v : b≤a+(n:ℝ) := by linarith [show b-a≤(n:ℝ) from Nat.le_ceil _]
  apply (intervalIntegral.integral_mono_interval le_rfl h v (f:=f)
    (ae_of_all _ (fun _ => sq_nonneg _)) (d.intervalIntegrable _ _)).trans
  have e := k.intervalIntegral_add_zsmul_eq (n:ℤ) a (fun _ _ => d.intervalIntegrable _ _)
  rw [k.intervalIntegral_add_eq a 0,zero_add] at e
  simp only [zsmul_eq_mul,Int.cast_natCast,mul_one] at e
  rw [e]
  exact mul_le_mul_of_nonneg_right u.le (intervalIntegral.integral_nonneg
    (by norm_num) (fun _ _ => sq_nonneg _))

theorem ratioEnergy {A t : ℝ} (hA : 0≤A) (ht : 0<t) {g : ℝ → ℂ}
    (p : Function.Periodic g 1) (c : Continuous g) :
    (∫ r in (0:ℝ)..A, ‖g (t*r)‖^2) ≤ (A+1/t)*meanSquare g := by
  rw [intervalIntegral.integral_comp_mul_left (fun y => ‖g y‖^2) ht.ne',mul_zero,smul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (periodEnergy (mul_nonneg ht.le hA) p c)
    (inv_nonneg.mpr ht.le))
  exact le_of_eq (by field_simp;ring)

#print axioms timeCS
#print axioms meanBound
#print axioms periodEnergy
#print axioms ratioEnergy
end BoxCount
