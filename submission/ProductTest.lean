import BoxIntegral

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

abbrev Factors (n : ℕ) := Fin n → ℝ → ℂ

structure Controlled (B : ℝ) (f : ℝ → ℂ) : Prop where
  cont : Continuous f
  period : Function.Periodic f 1
  lip : ∃ L : ℝ, ∀ s t, ‖f s-f t‖≤L*|s-t|
  energy : meanSquare f≤B
  summ : Summable (weightedTerm f)
  series : (∑' n, weightedTerm f n)^2≤B

theorem testControl {δ : ℝ} (hp : 0<δ) (hd : δ≤1/4) :
    ∃ C : ℝ, 1≤C ∧ ∀ N : ℝ, 1≤N → ∀ f, testFunction N δ f →
      Controlled (C*(N^δ)^3*(1+Real.log N)) f := by
  obtain ⟨C,u,k⟩ := periodicEstimates hp hd
  refine ⟨C,u,?_⟩
  intro N h f w
  obtain ⟨⟨c,p,_,l,e⟩,s,r⟩ := k N h f w
  have y := Real.log_nonneg h
  have t : 0<C := by linarith
  exact ⟨c,p,⟨_,l⟩,e.trans (le_mul_of_one_le_right (by positivity) (by linarith)),s,r⟩

variable {n : ℕ} {A B : ℝ} {F : Factors n} {g : ℝ → ℂ}

def testProduct (F : Factors n) (g : ℝ → ℂ) (t : ℝ) (x : Ratios n) :=
  (∏ i, F i (t*x i))*g t

def productMean (F : Factors n) (g : ℝ → ℂ) :=
  (∏ i, coefficient (F i) 0)*coefficient g 0

theorem product_cont (k : ∀ i, Continuous (F i)) (c : Continuous g) :
    Continuous (Function.uncurry (testProduct F g)) := by
  unfold Function.uncurry testProduct
  apply Continuous.mul _ (c.comp continuous_fst)
  exact continuous_finsetProd _ fun i _ =>
    (k i).comp (continuous_fst.mul ((continuous_apply i).comp continuous_snd))

theorem product_fixed (k : ∀ i, Continuous (F i)) (c : Continuous g) (x : Ratios n) :
    Continuous (fun t => testProduct F g t x) :=
  (product_cont k c).comp (continuous_id.prodMk continuous_const)

theorem productFormula (F : Factors n) (g : ℝ → ℂ) (t A : ℝ) (h : 0≤A) :
    (∫ x, ‖testProduct F g t x‖^2 ∂ratioLaw A n) =
      (∏ i, ∫ r in (0:ℝ)..A, ‖F i (t*r)‖^2)*‖g t‖^2 := by
  simp only [testProduct,norm_mul,norm_prod,mul_pow,integral_mul_const,
    intervalIntegral.integral_of_le h]
  rw [←integral_fintype_prod_eq_prod (E:=fun _ : Fin n => ℝ)
    (μ:=fun _ => volume.restrict (Set.Ioc (0:ℝ) A)) (fun i r => ‖F i (t*r)‖^2)]
  simp only [prod_pow,ratioLaw]

theorem productAt (k : ∀ i, Controlled B (F i)) (hA : 0≤A) (g : ℝ → ℂ)
    {s t : ℝ} (hs : 0<s) (h : s≤t) :
    (∫ x, ‖testProduct F g t x‖^2 ∂ratioLaw A n) ≤
      ((A+1/s)*B)^n * ‖g t‖^2 := by
  rw [productFormula _ _ _ A hA]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have e : ((A+1/s)*B)^n = ∏ _ : Fin n, ((A+1/s)*B) := by simp
  rw [e]
  apply prod_le_prod₀
  · exact fun i _ => intervalIntegral.integral_nonneg hA (fun _ _ => sq_nonneg _)
  intro i _
  have v := hs.trans_le h
  apply (ratioEnergy hA v (k i).period (k i).cont).trans
  have y : 0≤meanSquare (F i) := intervalIntegral.integral_nonneg (by norm_num)
    (fun _ _ => sq_nonneg _)
  exact mul_le_mul (add_le_add le_rfl (one_div_le_one_div_of_le hs h)) (k i).energy y
    (by positivity)

#print axioms testControl
#print axioms product_cont
#print axioms product_fixed
#print axioms productFormula
#print axioms productAt
end BoxCount
