import ScaleControl

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {A B a b : ℝ} {F : Factors n} {g : ℝ → ℂ}


theorem cutDeviation (k : ∀ i, Controlled B (F i)) (z : Controlled B g)
    (a b c : ℝ) (x : Ratios n) :
    deviation F g a c x = deviation F g a b x + deviation F g b c x := by
  have d := product_fixed (fun i => (k i).cont) z.cont x
  unfold deviation
  rw [←intervalIntegral.integral_add_adjacent_intervals (d.intervalIntegrable (μ:=volume) a b)
    (d.intervalIntegrable _ c),show c-a=b-a+(c-b) by ring,add_smul]
  ring

def treeCost (F : Factors n) (g : ℝ → ℂ) (h : ℝ) :
    ℕ → ℝ → Ratios n → ℝ
  | 0, a, x => ‖deviation F g a (a+h) x‖^2
  | m+1, a, x => ‖deviation F g a (a+2^(m+1)*h) x‖^2 +
    treeCost F g h m a x + treeCost F g h m (a+2^m*h) x

theorem treeCont (k : ∀ i, Controlled B (F i)) (z : Controlled B g)
    (h : ℝ) (m : ℕ) (a : ℝ) : Continuous (treeCost F g h m a) := by
  induction m generalizing a with
  | zero => exact (devCont k z a (a+h)).norm.pow 2
  | succ m ih =>
    exact (((devCont k z a (a+2^(m+1)*h)).norm.pow 2).add (ih a)).add (ih _)

theorem treeCovers (F : Factors n) (g : ℝ → ℂ) (h : ℝ) (m : ℕ) (a : ℝ) (x : Ratios n) :
    ‖deviation F g a (a+2^m*h) x‖^2 ≤ treeCost F g h m a x := by
  induction m generalizing a with
  | zero => simp [treeCost]
  | succ m ih =>
    rw [treeCost]
    have l := (sq_nonneg _).trans (ih a)
    have r := (sq_nonneg _).trans (ih (a+2^m*h))
    linarith

theorem treePositive (F : Factors n) (g : ℝ → ℂ) (h : ℝ) (m : ℕ) (a : ℝ) (x : Ratios n) :
    0 ≤ treeCost F g h m a x := (sq_nonneg _).trans (treeCovers F g h m a x)

theorem splitCost {s A B : ℝ} (hs : 0<s) {u v : ℂ} (p : ‖u‖^2 ≤ A)
    (q : ‖v‖^2 ≤ s*B) : ‖u+v‖^2 ≤ (s+1)*(A+B) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans
  apply le_of_mul_le_mul_left _ hs
  nlinarith only [sq_nonneg (s*‖u‖-‖v‖),
    mul_le_mul_of_nonneg_left p (by positivity : 0≤s*(s+1)),
    mul_le_mul_of_nonneg_left q (by positivity : 0≤s+1)]

#print axioms cutDeviation
#print axioms treeCont
#print axioms treeCovers
#print axioms treePositive
#print axioms splitCost
end BoxCount
