import CubeVariance

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {A B a b : ℝ} {F : Factors n} {g : ℝ → ℂ}

theorem timeAbsCS {a b : ℝ} (h : a<b) {g : ℝ → ℂ} (hg : Continuous g) :
    (∫ t in a..b, ‖g t‖)^2 ≤ (b-a)*(∫ t in a..b, ‖g t‖^2) := by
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
  have me : (∫ t in a..b, ‖g t‖)=m*(b-a) := (div_mul_cancel₀ _ u.ne').symm
  rw [me] at q ⊢
  linarith only [mul_nonneg u.le q]


theorem lawCS (hA : 0<A) {f : Ratios n → ℝ} (c : Continuous f) :
    (∫ x, f x ∂ratioLaw A n)^2 ≤ A^n * ∫ x, f x^2 ∂ratioLaw A n := by
  let m := (∫ x, f x ∂ratioLaw A n)/A^n
  have q : 0≤∫ x, f x^2-2*m*f x+m^2 ∂ratioLaw A n :=
    integral_nonneg (fun x => by change 0≤_ ; nlinarith [sq_nonneg (f x-m)])
  have w : Integrable (fun x => f x^2) (ratioLaw A n) := lawInt (c.pow 2) _
  have e := (lawInt c A).const_mul (2*m)
  rw [integral_add (f:=fun x => f x^2-2*m*f x) (w.sub e) (integrable_const _),
    integral_sub w e,integral_const_mul,integral_const,smul_eq_mul,boxMass hA.le] at q
  have me : (∫ x, f x ∂ratioLaw A n)=m*A^n := (div_mul_cancel₀ _ (by positivity)).symm
  rw [me] at q ⊢
  linarith only [mul_nonneg (pow_nonneg hA.le n) q]

def earlyScore (F : Factors n) (g : ℝ → ℂ) (a b : ℝ) (x : Ratios n) :=
  ∫ t in a..b, ‖testProduct F g t x‖

def earlyAverage (F : Factors n) (g : ℝ → ℂ) (a b A : ℝ) :=
  ∫ x, earlyScore F g a b x ∂ratioLaw A n

theorem earlyCont (k : ∀ i, Controlled B (F i)) (z : Controlled B g) (a b : ℝ) :
    Continuous (earlyScore F g a b) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun x t => ‖testProduct F g t x‖)
  exact ((product_cont (fun i => (k i).cont) z.cont).comp continuous_swap).norm

theorem earlyBasic (k : ∀ i, Controlled B (F i)) (z : Controlled B g)
    (hA : 0<A) (hB : 0≤B) (ha : 0<a) (h : a<b) :
    earlyAverage F g a b A ^ 2 ≤
      A^n * ((b-a)*(((A+1/a)*B)^n * ((b-a+1)*B))) := by
  have c := earlyCont k z a b
  have d := windowCont k z a b
  have w : Continuous (fun x => earlyScore F g a b x ^ 2) := c.pow 2
  have e := averagedEnergy k z hA.le hB h.le ha
  apply (lawCS hA c).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have u : Continuous (fun x => (b-a)*windowCost F g a b x) := continuous_const.mul d
  apply (integral_mono (lawInt w A) (lawInt u A) (fun x =>
    timeAbsCS h (product_fixed (fun i => (k i).cont) z.cont x))).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left e (by linarith)

#print axioms timeAbsCS
#print axioms lawCS
#print axioms earlyCont
#print axioms earlyBasic
end BoxCount
