import ProductTest

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {A B a b : ℝ} {F : Factors n} {g : ℝ → ℂ}

def windowCost (F : Factors n) (g : ℝ → ℂ) (a b : ℝ) (x : Ratios n) :=
  ∫ t in a..b, ‖testProduct F g t x‖^2

def deviation (F : Factors n) (g : ℝ → ℂ) (a b : ℝ) (x : Ratios n) :=
  (∫ t in a..b, testProduct F g t x) - (b-a:ℝ) • productMean F g

theorem windowCont (k : ∀ i, Controlled B (F i)) (z : Controlled B g) (a b : ℝ) :
    Continuous (windowCost F g a b) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun x t => ‖testProduct F g t x‖^2)
  exact (((product_cont (fun i => (k i).cont) z.cont).comp continuous_swap).norm.pow 2)

theorem devCont (k : ∀ i, Controlled B (F i)) (z : Controlled B g) (a b : ℝ) :
    Continuous (deviation F g a b) := by
  apply Continuous.sub _ continuous_const
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun x t => testProduct F g t x)
  exact (product_cont (fun i => (k i).cont) z.cont).comp continuous_swap

theorem averagedEnergy (k : ∀ i, Controlled B (F i)) (z : Controlled B g)
    (hA : 0≤A) (hB : 0≤B) (h : a≤b) (ha : 0<a) :
    (∫ x, windowCost F g a b x ∂ratioLaw A n) ≤
      ((A+1/a)*B)^n * ((b-a+1)*B) := by
  unfold windowCost
  have d : Continuous (fun p : ℝ × Ratios n => ‖testProduct F g p.1 p.2‖^2) :=
    (product_cont (fun i => (k i).cont) z.cont).norm.pow 2
  rw [boxSwap h (fun t x => ‖testProduct F g t x‖^2) d]
  have u := (pairInt d A a b).integral_prod_left
  have v : IntervalIntegrable (fun t => ∫ x, ‖testProduct F g t x‖^2 ∂ratioLaw A n) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr u
  have w : Continuous (fun t => ((A+1/a)*B)^n * ‖g t‖^2) :=
    continuous_const.mul (z.cont.norm.pow 2)
  apply (intervalIntegral.integral_mono_on h v (w.intervalIntegrable _ _)
    (fun t ht => productAt k hA g ha ht.1)).trans
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((periodEnergy h z.period z.cont).trans
    (mul_le_mul_of_nonneg_left z.energy (by linarith))) (by positivity)

theorem meanProdBound (k : ∀ i, Controlled B (F i)) (z : Controlled B g)
    (hB : 0≤B) : ‖productMean F g‖^2 ≤ B^n*B := by
  rw [productMean,norm_mul,mul_pow,norm_prod,←prod_pow]
  apply mul_le_mul _ ((meanBound z.cont).trans z.energy) (sq_nonneg _) (by positivity)
  have u : B^n=∏ _ : Fin n, B := by simp
  rw [u]
  exact prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ =>
    (meanBound (k i).cont).trans (k i).energy

theorem splitNorm (x y : ℂ) : ‖x+y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
  have v := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

#print axioms windowCont
#print axioms devCont
#print axioms averagedEnergy
#print axioms meanProdBound
#print axioms splitNorm
end BoxCount
