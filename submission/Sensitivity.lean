import BadCount

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {A B a b : ℝ} {F : Factors n} {g : ℝ → ℂ}


theorem productDifference {M R : ℝ} (hm : 0≤M) (hr : 0≤R)
    (u v : Fin n → ℂ) (z : ℂ) (hz : ‖z‖≤M)
    (hu : ∀ i, ‖u i‖≤M) (hv : ∀ i, ‖v i‖≤M) (w : ∀ i, ‖u i-v i‖≤R) :
    ‖(∏ i, u i)*z - (∏ i, v i)*z‖ ≤ n*M^n*R := by
  induction n with
  | zero => simp
  | succ n ih =>
    let x := fun i : Fin n => u i.succ
    let y := fun i : Fin n => v i.succ
    have p := ih x y (fun i => hu i.succ) (fun i => hv i.succ) (fun i => w i.succ)
    have q : ‖(∏ i, y i)*z‖ ≤ M^n*M := by
      rw [norm_mul,norm_prod]
      apply mul_le_mul _ hz (norm_nonneg _) (by positivity)
      simpa using prod_le_prod₀ (s:=univ) (f:=fun i => ‖y i‖) (g:=fun _ => M)
        (fun _ _ => norm_nonneg _) (fun i _ => hv i.succ)
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
    change ‖(u 0*(∏ i, x i))*z - (v 0*(∏ i, y i))*z‖≤_
    rw [show (u 0*(∏ i, x i))*z - (v 0*(∏ i, y i))*z =
      u 0*((∏ i, x i)*z-(∏ i, y i)*z)+(u 0-v 0)*((∏ i, y i)*z) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    apply (add_le_add (mul_le_mul (hu _) p (norm_nonneg _) hm)
      (mul_le_mul (w _) q (norm_nonneg _) hr)).trans
    push_cast
    rw [pow_succ]
    exact le_of_eq (by ring)

def variation (n : ℕ) (N U r : ℝ) :=
  (n:ℝ)*(25*N^2)^n*((2+200*Real.pi)*N^4*(U*r))

theorem productVariation {N U r t : ℝ} {x y : Ratios n} {δ : ℝ}
    (k : ∀ i, profile N δ B (F i)) (z : profile N δ B g)
    (hr : 0≤r) (ht : |t|≤U) (d : ∀ i, |x i-y i|≤r) :
    ‖testProduct F g t x-testProduct F g t y‖≤variation n N U r := by
  have u : 0≤U := (abs_nonneg _).trans ht
  unfold testProduct variation
  apply productDifference (by positivity) (by positivity) _ _ _ (z.2.2.1 _)
    (fun i => (k i).2.2.1 _) (fun i => (k i).2.2.1 _)
  intro i
  apply ((k i).2.2.2.1 _ _).trans
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ht (d i) (abs_nonneg _) u) (by positivity)

#print axioms productDifference
#print axioms productVariation
end BoxCount
