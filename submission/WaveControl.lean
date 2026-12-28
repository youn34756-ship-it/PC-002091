import HarmonicCost

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem norm_phase (x : ℝ) : ‖phase x‖=1 := by
  simpa only [wave_phase,Int.cast_one,one_mul] using norm_wave 1 x

theorem phase_step (s : ℝ) : ‖phase s-1‖ ≤ 2*Real.pi*|s| := by
  have t : phase s=Complex.exp (Complex.I*((2*Real.pi*s:ℝ):ℂ)) := by
    unfold phase;push_cast;congr 1;ring
  rw [t,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul]
  have h : |Real.sin (2*Real.pi*s/2)| ≤ |2*Real.pi*s/2| := Real.abs_sin_le_abs
  rw [abs_div,abs_mul (2*Real.pi),abs_of_pos (by positivity : 0<2*Real.pi),
    abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem phase_distance (s t : ℝ) : ‖phase s-phase t‖ ≤ 2*Real.pi*|s-t| := by
  have e : phase s - phase t = phase t * (phase (s-t)-1) := by
    rw [mul_sub,mul_one,phase,phase,phase,←Complex.exp_add]
    push_cast;congr 2;ring
  rw [e,norm_mul,norm_phase,one_mul]
  exact phase_step _

theorem wave_distance (n : ℤ) (s t : ℝ) :
    ‖wave n s-wave n t‖ ≤ 2*Real.pi*n.natAbs*|s-t| := by
  rw [wave_phase,wave_phase]
  apply (phase_distance _ _).trans
  have e : |(n:ℝ)|=n.natAbs := by rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
  rw [←mul_sub,abs_mul,e,←mul_assoc]

theorem trig_lip {N : ℝ} (h : 0<N) (R : ℕ) (a b : ℤ) (s t : ℝ) :
    ‖trigTest N R a b s-trigTest N R a b t‖ ≤
      (2*(R:ℝ)+1)^2*(1/N*(2*Real.pi*R^2*|s-t|)) := by
  unfold trigTest poly
  rw [←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have sz : ((squarePairs R).card:ℝ)=(2*(R:ℝ)+1)^2 := by exact_mod_cast squareSize R
  rw [←sz,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro z hz
  have e := mem_Icc.mp (range_frequency hz)
  have u : ((frequency z).natAbs:ℝ) ≤ (R:ℝ)^2 := by
    exact_mod_cast (show ((frequency z).natAbs:ℤ) ≤ (R:ℤ)^2 by omega)
  rw [←mul_sub,norm_mul,weight_size h]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (wave_distance _ _ _).trans
  gcongr

#print axioms norm_phase
#print axioms phase_step
#print axioms phase_distance
#print axioms wave_distance
#print axioms trig_lip
end BoxCount
