import ShortVariance

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {A B a b : ℝ} {F : Factors (n+1)} {g : ℝ → ℂ}


def rest (F : Factors (n+1)) : Factors n := fun i => F i.succ

theorem separate (F : Factors (n+1)) (g : ℝ → ℂ) (t r : ℝ) (y : Ratios n) :
    testProduct F g t (pushRatio (r,y)) =
    F 0 (t*r)*testProduct (rest F) g t y := by
  simp only [testProduct,Fin.prod_univ_succ,pushRatio,Fin.cons_zero,
    Fin.cons_succ,rest,mul_assoc]

theorem removeFactor (k : ∀ i, Controlled B (F i)) (z : Controlled B g)
    (a b r : ℝ) (y : Ratios n) :
    deviation F g a b (pushRatio (r,y)) =
      interaction (F 0) (fun t => testProduct (rest F) g t y) a b r +
      coefficient (F 0) 0 * deviation (rest F) g a b y := by
  have d := product_fixed (F:=rest F) (fun i => (k i.succ).cont) z.cont y
  have u : Continuous (fun t => F 0 (t*r)*testProduct (rest F) g t y) :=
    ((k 0).cont.comp (continuous_id.mul continuous_const)).mul d
  have v : Continuous (fun t => coefficient (F 0) 0*testProduct (rest F) g t y) :=
    continuous_const.mul d
  have j : productMean F g = coefficient (F 0) 0 * productMean (rest F) g := by
    simp only [productMean,Fin.prod_univ_succ,rest,mul_assoc]
  simp only [deviation,interaction,separate,sub_mul,j]
  rw [intervalIntegral.integral_sub (u.intervalIntegrable _ _) (v.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,Complex.real_smul,Complex.real_smul]
  ring

theorem firstVariance (k : ∀ i, Controlled B (F i)) (z : Controlled B g)
    (hA : 0≤A) (h : a<b) (y : Ratios n) :
    (∫ r in (0:ℝ)..A, ‖deviation F g a b (pushRatio (r,y))‖^2) ≤
      2*B*windowCost (rest F) g a b y + 2*A*B*‖deviation (rest F) g a b y‖^2 := by
  let G := fun t => testProduct (rest F) g t y
  have d : Continuous G := product_fixed (F:=rest F) (fun i => (k i.succ).cont) z.cont y
  have u : Continuous (fun r => ‖interaction (F 0) G a b r‖^2) :=
    (interaction_cont (k 0).cont d a b).norm.pow 2
  have c : Continuous (fun r => ‖deviation F g a b (pushRatio (r,y))‖^2) :=
    ((devCont k z a b).comp (continuousPush.comp (continuous_id.prodMk continuous_const))).norm.pow 2
  let v := coefficient (F 0) 0 * deviation (rest F) g a b y
  have w : Continuous (fun r => 2*‖interaction (F 0) G a b r‖^2) := continuous_const.mul u
  have w' : Continuous (fun r => 2*‖interaction (F 0) G a b r‖^2 + 2*‖v‖^2) := w.add continuous_const
  apply (intervalIntegral.integral_mono_on hA (c.intervalIntegrable _ _)
    (w'.intervalIntegrable _ _)
    (fun r _ => by rw [removeFactor k z];exact splitNorm _ _)).trans
  rw [intervalIntegral.integral_add (w.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  obtain ⟨L,lip⟩ := (k 0).lip
  have s := (oneRatio h (k 0).period (k 0).cont lip (k 0).summ d hA).trans
    (mul_le_mul_of_nonneg_right (k 0).series (intervalIntegral.integral_nonneg h.le
      (fun _ _ => sq_nonneg _)))
  have m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((meanBound (k 0).cont).trans (k 0).energy)
    (sq_nonneg ‖deviation (rest F) g a b y‖)) hA
  simp only [v,norm_mul,mul_pow,windowCost]
  unfold G at s
  linarith only [m,s]

#print axioms separate
#print axioms removeFactor
#print axioms firstVariance
end BoxCount
