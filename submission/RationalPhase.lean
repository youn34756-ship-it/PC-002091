import SmallRotation

open MeasureTheory Filter Finset
namespace BoxCount

def phaseQ (m : ℕ) (s : ℚ) := rotateQ m (2*piQ m*Int.fract s)

theorem expDistance (x y : ℝ) :
    ‖Complex.exp (Complex.I*x)-Complex.exp (Complex.I*y)‖ ≤ |x-y| := by
  have e : Complex.exp (Complex.I*x)-Complex.exp (Complex.I*y)=
      Complex.exp (Complex.I*y)*(Complex.exp (Complex.I*((x-y:ℝ):ℂ))-1) := by
    rw [mul_sub,mul_one,←Complex.exp_add]
    push_cast;congr 2;ring
  rw [e,norm_mul,mul_comm Complex.I (y:ℂ),Complex.norm_exp_ofReal_mul_I,one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul]
  have h : |Real.sin ((x-y)/2)| ≤ |(x-y)/2| := Real.abs_sin_le_abs
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem phaseFraction (s : ℚ) : phase s=phase ((Int.fract s:ℚ):ℝ) := by
  have e : (s:ℝ)=((Int.fract s:ℚ):ℝ)+⌊s⌋ := by exact_mod_cast (Int.fract_add_floor s).symm
  have t : phase (⌊s⌋:ℝ)=1 := by
    rw [phase,Complex.ofReal_intCast,mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [e,phase_add,t,mul_one]

theorem phaseAccuracy {m : ℕ} (p : 8≤m) (s : ℚ) :
    ‖phase s-embedQ (phaseQ m s)‖≤136/(m:ℝ) := by
  have h : 0<m := by omega
  let r := Int.fract s
  have a : 0≤(r:ℝ) := by exact_mod_cast Int.fract_nonneg s
  have b : (r:ℝ)≤1 := by exact_mod_cast (Int.fract_lt_one s).le
  have u : 0≤(piQ m:ℝ) := by exact_mod_cast (piSize h).1
  have v : (piQ m:ℝ)≤4 := by exact_mod_cast (piSize h).2
  let x := 2*piQ m*r
  have ex : (x:ℝ)=2*(piQ m:ℝ)*r := by simp [x]
  have w : |(x:ℝ)|≤8 := by
    rw [ex,abs_of_nonneg (by positivity : 0≤2*(piQ m:ℝ)*r)]
    nlinarith
  rw [phaseFraction]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (Complex.I*((x:ℝ):ℂ))) _).trans
  have j : phase (r:ℝ)=Complex.exp (Complex.I*((2*Real.pi*r:ℝ):ℂ)) := by
    unfold phase;push_cast;congr 1;ring
  rw [j]
  apply (add_le_add (expDistance _ _) (rotateAccuracy p w)).trans
  rw [ex,show 2*Real.pi*r-2*(piQ m:ℝ)*r=2*(Real.pi-(piQ m:ℝ))*r by ring,
    abs_mul,abs_mul,abs_of_nonneg a,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have e := mul_le_of_le_one_right (by positivity : 0≤2*|Real.pi-(piQ m:ℝ)|) b
  have j' : (136:ℝ)/m = 2*(4*(1/(m:ℝ)))+128/m := by ring
  rw [j']
  linarith only [e,piAccuracy h]

#print axioms expDistance
#print axioms phaseFraction
#print axioms phaseAccuracy
end BoxCount
