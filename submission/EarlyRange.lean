import EarlyAverage

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {A B a b : ℝ} {F : Factors (n+1)} {g : ℝ → ℂ}


theorem earlyJoin (k : ∀ i, Controlled B (F i)) (z : Controlled B g) (a b c A : ℝ) :
    earlyAverage F g a c A =
    earlyAverage F g a b A + earlyAverage F g b c A := by
  unfold earlyAverage
  rw [←integral_add (lawInt (earlyCont k z a b) A) (lawInt (earlyCont k z b c) A)]
  refine integral_congr_ae (ae_of_all _ (fun x => ?_))
  have d := (product_fixed (fun i => (k i).cont) z.cont x).norm
  exact (intervalIntegral.integral_add_adjacent_intervals
    (d.intervalIntegrable _ _) (d.intervalIntegrable _ _)).symm

theorem earlySegment (k : ∀ i, Controlled B (F i)) (z : Controlled B g)
    (hA : 0<A) (hB : 0≤B) (ha : 0<a) (ha' : a≤1) (h : a≤b) (u : b≤2*a) :
    earlyAverage F g a b A ^ 2 ≤
      2*(A*(A+1))^(n+1)*B^(n+2)*(1/a)^n := by
  rcases h.eq_or_lt with rfl|h
  · simp only [earlyAverage,earlyScore,intervalIntegral.integral_same,integral_zero,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    positivity
  apply (earlyBasic k z hA hB ha h).trans
  have t : b-a≤a := by linarith
  have v : b-a+1≤2 := by linarith
  have l : 0<b-a := by linarith
  have e : A+1/a≤(A+1)*(1/a) := by
    field_simp
    nlinarith
  apply le_trans (b:=A^(n+1)*(a*(((A+1)*(1/a)*B)^(n+1)*(2*B))))
  · gcongr
  · simp only [mul_pow,pow_succ]
    exact le_of_eq (by field_simp)

theorem earlyRange (k : ∀ i, Controlled B (F i)) (z : Controlled B g)
    (hA : 0<A) (hB : 0≤B) (hn : 2≤n) (ha : 0<a) (ha' : a≤1) :
    earlyAverage F g a 1 A ^ 2 ≤
      8*(A*(A+1))^(n+1)*B^(n+2)*(1/a)^n := by
  suffices ∀ m : ℕ, 1≤(m:ℝ)*a → earlyAverage F g a 1 A ^ 2 ≤
      8*(A*(A+1))^(n+1)*B^(n+2)*(1/a)^n by
    exact this ⌈1/a⌉₊ ((div_le_iff₀ ha).mp (Nat.le_ceil _))
  intro m
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    intro hm
    push_cast at hm
    by_cases u : 1≤2*a
    · exact (earlySegment k z hA hB ha ha' ha' u).trans (by gcongr; norm_num)
    have t : 2*a≤1 := by linarith
    have e := earlySegment k z hA hB ha ha' (show a≤2*a by linarith) le_rfl
    have d := ih (a:=2*a) (by positivity) t (by linarith)
    have w : (1/(2*a))^n*4 ≤ (1/a)^n := by
      have l : (4:ℝ)≤2^n := by
        rw [← show (2:ℝ)^2=4 by norm_num]
        exact pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) hn
      apply (mul_le_mul_of_nonneg_left l (pow_nonneg (by positivity : 0≤1/(2*a)) n)).trans
      rw [←mul_pow]
      exact le_of_eq (by congr 1;field_simp)
    have p := mul_le_mul_of_nonneg_left w
      (show 0≤(A*(A+1))^(n+1)*B^(n+2) by positivity)
    rw [earlyJoin k z a (2*a)]
    nlinarith only [e,d,p,sq_nonneg (earlyAverage F g a (2*a) A - earlyAverage F g (2*a) 1 A)]

#print axioms earlyJoin
#print axioms earlySegment
#print axioms earlyRange
end BoxCount
