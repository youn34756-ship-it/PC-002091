import FourierExpansion

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def spectral (g : ℝ → ℂ) (a b y : ℝ) := ∫ t in a..b, phase (y*t)*g t

theorem spectral_cont {g : ℝ → ℂ} (hg : Continuous g) (a b : ℝ) :
    Continuous (spectral g a b) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun y t => phase (y*t)*g t)
  unfold phase Function.uncurry
  fun_prop

theorem phase_add (x y : ℝ) : phase (x+y)=phase x*phase y := by
  simp only [phase,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem sampledCoeff {a b : ℝ} (h : a<b) (g : ℝ → ℂ) (y : ℝ) (k : ℕ) :
    fourierCoeffOn h (fun t => phase (y*t)*g t) (-(k:ℤ)) =
      (1/(b-a)) • spectral g a b (y+k/(b-a)) := by
  rw [fourierCoeffOn_eq_integral,spectral,neg_neg]
  apply congrArg (fun z : ℂ => (1/(b-a)) • z)
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [fourier_coe_apply,smul_eq_mul,add_mul,phase_add,mul_left_comm]
  have e : Complex.exp (2*Real.pi*Complex.I*((k:ℤ):ℂ)*t/((b-a:ℝ):ℂ)) =
      phase ((k/(b-a))*t) := by
    unfold phase;push_cast;congr 1;ring
  rw [e,mul_assoc]

theorem continuousMem {a b : ℝ} {g : ℝ → ℂ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Set.Ioc a b)) := by
  obtain ⟨B,u⟩ := (isCompact_Icc (a:=a) (b:=b)).exists_bound_of_continuousOn
    (f:=g) hg.continuousOn
  apply MemLp.of_bound hg.aestronglyMeasurable B
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact u _ (Set.Ioc_subset_Icc_self ht)

theorem sampleEnergy {a b : ℝ} (h : a<b) {g : ℝ → ℂ} (hg : Continuous g)
    (y : ℝ) (K : ℕ) :
    ∑ j ∈ range K, ‖spectral g a b (y+j/(b-a))‖^2 ≤ (b-a)*(∫ t in a..b, ‖g t‖^2) := by
  let f (t : ℝ) := phase (y*t)*g t
  have w : 0<b-a := by linarith
  have c : Continuous f := by unfold f phase;fun_prop
  have p := hasSum_sq_fourierCoeffOn h (continuousMem c)
  let S := (range K).image (fun i : ℕ => -(i:ℤ))
  have q := sum_le_hasSum S (fun n _ => sq_nonneg _) p
  have bnd (x : ℝ) : ‖f x‖=‖g x‖ := by unfold f;rw [norm_mul,norm_phase,one_mul]
  unfold S at q
  rw [sum_image (by intro i _ j _ e;simpa using e),smul_eq_mul] at q
  simp only [bnd] at q
  have u (i : ℕ) : ‖fourierCoeffOn h f (-(i:ℤ))‖^2 =
      (1/(b-a))^2 * ‖spectral g a b (y+i/(b-a))‖^2 := by
    unfold f
    rw [sampledCoeff,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<1/(b-a)),mul_pow]
  simp only [u,←mul_sum] at q
  field_simp at q ⊢
  exact q

#print axioms spectral_cont
#print axioms phase_add
#print axioms sampledCoeff
#print axioms continuousMem
#print axioms sampleEnergy
end BoxCount
