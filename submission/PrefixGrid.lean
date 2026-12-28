import IntervalTree

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {A B a b : ℝ} {F : Factors n} {g : ℝ → ℂ}


theorem gridPrefix (k : ∀ i, Controlled B (F i)) (z : Controlled B g)
    (h : ℝ) (m : ℕ) (a : ℝ) (x : Ratios n) (j : ℕ) (hj : j≤2^m) :
    ‖deviation F g a (a+j*h) x‖^2 ≤ (m+1:ℝ)*treeCost F g h m a x := by
  induction m generalizing a j with
  | zero =>
    norm_num at hj
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · simp [deviation,treeCost]
    · simp [treeCost]
  | succ m ih =>
    push_cast
    rw [treeCost]
    have l := treePositive F g h m a x
    have r := treePositive F g h m (a+2^m*h) x
    have s : 0<(m:ℝ)+1 := by positivity
    by_cases q : j≤2^m
    · exact (ih a j q).trans (mul_le_mul (by linarith)
        (by linarith [sq_nonneg ‖deviation F g a (a+2^(m+1)*h) x‖]) l (by positivity))
    · have t : j-2^m ≤ 2^m := by rw [pow_succ] at hj;omega
      have w := ih (a+2^m*h) (j-2^m) t
      have u : a+2^m*h+((j-2^m:ℕ):ℝ)*h=a+j*h := by
        rw [Nat.cast_sub (by omega)]
        push_cast;ring
      rw [u] at w
      rw [cutDeviation k z a (a+2^m*h)]
      apply (splitCost s (treeCovers F g h m a x) w).trans
      exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖deviation F g a (a+2^(m+1)*h) x‖]) (by positivity)

def prefixCost (F : Factors n) (g : ℝ → ℂ) (h : ℝ) (m : ℕ) (a : ℝ) (x : Ratios n) :=
  (m+1:ℝ)*treeCost F g h m a x

theorem prefixCont (k : ∀ i, Controlled B (F i)) (z : Controlled B g)
    (h : ℝ) (m : ℕ) (a : ℝ) : Continuous (prefixCost F g h m a) :=
  continuous_const.mul (treeCont k z h m a)

theorem treeAverage (k : ∀ i, Controlled B (F i)) (z : Controlled B g)
    (hA : 0≤A) (hB : 0≤B) {h : ℝ} (hh : 0≤h) (m : ℕ) (ha : 1≤a) :
    (∫ x, treeCost F g h m a x ∂ratioLaw A n) ≤
      (m+1:ℝ)*6*(2^m*h)*B*(8*(A+1)*B)^n := by
  induction m generalizing a with
  | zero =>
    simp only [treeCost,Nat.cast_zero,zero_add,one_mul,pow_zero]
    simpa using cubeVariance k z hA hB (show a≤a+h by linarith) ha
  | succ m ih =>
    have t : 0≤2^m*h := by positivity
    have u := ih ha
    have v := ih (show 1≤a+2^m*h by linarith)
    have r := cubeVariance k z hA hB (show a≤a+2^(m+1)*h by
      exact le_add_of_nonneg_right (by positivity)) ha
    have d : Continuous (fun x => ‖deviation F g a (a+2^(m+1)*h) x‖^2) :=
      (devCont k z _ _).norm.pow 2
    have l := lawInt (treeCont k z h m a) A
    have w := lawInt (treeCont k z h m (a+2^m*h)) A
    simp only [treeCost]
    rw [integral_add (f:=fun x => ‖deviation F g a (a+2^(m+1)*h) x‖^2+treeCost F g h m a x) ((lawInt d A).add l) w, integral_add (lawInt d A) l]
    push_cast
    rw [pow_succ (2:ℝ) m] at r ⊢
    linarith only [r,u,v]

#print axioms gridPrefix
#print axioms prefixCont
#print axioms treeAverage
end BoxCount
