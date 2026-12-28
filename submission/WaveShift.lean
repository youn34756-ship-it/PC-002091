import PeriodicEstimates
import SummationImports

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem phase_lower {s : ℝ} (h : |s|≤1/2) : 4*|s|≤‖phase s-1‖ := by
  have t : phase s=Complex.exp (Complex.I*((2*Real.pi*s:ℝ):ℂ)) := by
    unfold phase;push_cast;congr 1;ring
  rw [t,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),show 2*Real.pi*s/2=Real.pi*s by ring]
  have a : 2*|s| ≤ Real.sin (Real.pi * |s|) := by
    have w := Real.mul_le_sin (show 0≤Real.pi*|s| by positivity)
      (by nlinarith [Real.pi_pos])
    convert w using 1
    field_simp
  rcases le_total 0 s with y|y
  · rw [abs_of_nonneg y] at a
    rw [abs_of_nonneg y];linarith [le_abs_self (Real.sin (Real.pi*s))]
  · rw [abs_of_nonpos y,mul_neg Real.pi,Real.sin_neg] at a
    rw [abs_of_nonpos y];linarith [neg_le_abs (Real.sin (Real.pi*s))]

theorem wave_split (n : ℤ) (x y : ℝ) : wave n (x+y)=wave n x * wave n y := by
  simp only [wave_phase,mul_add,phase,Complex.ofReal_add,Complex.exp_add]

theorem shiftFormula {f : ℝ → ℂ} (p : Function.Periodic f 1) (d : ℝ) (n : ℤ) :
    coefficient (fun x => f (x+d)) n=wave n d * coefficient f n := by
  let g (x : ℝ) := wave (-n) x*f x
  have gp : Function.Periodic g 1 := by intro x;unfold g;rw [period_wave,p x]
  have eq (x : ℝ) : wave (-n) x*f (x+d) = wave n d*g (x+d) := by
    have z : wave n d*wave (-n) d=1 := by
      rw [wave_phase,wave_phase,phase,phase,←Complex.exp_add]
      push_cast;rw [show (2:ℂ)*Real.pi*Complex.I*(n*d)+2*Real.pi*Complex.I*(-(n:ℂ)*d)=0 by ring,
        Complex.exp_zero]
    unfold g
    rw [wave_split]
    linear_combination -wave (-n) x*f (x+d)*z
  rw [coefficient_formula]
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_right,zero_add,
    add_comm (1:ℝ) d,gp.intervalIntegral_add_eq d 0,zero_add,coefficient_formula]

theorem diffFormula {f : ℝ → ℂ} (p : Function.Periodic f 1) (c : Continuous f)
    (d : ℝ) (n : ℤ) :
    coefficient (fun x => f (x+d)-f x) n=(wave n d-1)*coefficient f n := by
  have t := shiftFormula p d n
  rw [coefficient_formula] at t ⊢
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub
    (f:=fun x => wave (-n) x*f (x+d)) (g:=fun x => wave (-n) x*f x)
    (by apply Continuous.intervalIntegrable;exact (wave_cont _).mul (c.comp (continuous_id.add continuous_const)))
    (by apply Continuous.intervalIntegrable;exact (wave_cont _).mul c),t,←coefficient_formula,
    sub_mul,one_mul]

#print axioms phase_lower
#print axioms wave_split
#print axioms shiftFormula
#print axioms diffFormula
end BoxCount
