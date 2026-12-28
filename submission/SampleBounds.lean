import ExactPairs

open MeasureTheory Filter Finset
namespace BoxCount

abbrev Lookup := ℚ → PairQ
abbrev Table (n : ℕ) := Fin n → Lookup

structure Tracks (M L h : ℝ) (f : ℝ → ℂ) (u : Lookup) : Prop where
  cont : Continuous f
  size : ∀ t, ‖f t‖≤M
  approx : ∀ q : ℚ, ‖f q-embedQ (u q)‖≤h
  bound : ∀ q : ℚ, ‖embedQ (u q)‖≤M
  lip : ∀ s t, ‖f s-f t‖≤L*|s-t|

variable {M L : ℝ} {h : ℚ} {f : ℝ → ℂ} {u : Lookup}

theorem trackStep (c : Tracks M L h f u) (l : 0≤L)
    {q : ℚ} {t r : ℝ} (e : |t-q|≤r) :
    ‖f t-embedQ (u q)‖≤L*r+h := by
  exact (norm_sub_le_norm_sub_add_norm_sub (f t) (f q) _).trans
    (add_le_add ((c.lip _ _).trans (mul_le_mul_of_nonneg_left e l)) (c.approx q))

def meanQ (h : ℚ) (m : ℕ) (u : Lookup) :=
  leftQ h m (fun i => u (i*h))

theorem meanError (c : Tracks M L h f u) (l : 0≤L) (p : 0<h)
    {m : ℕ} (e : (m:ℝ)*h=1) :
    ‖coefficient f 0-embedQ (meanQ h m u)‖≤L*h+h := by
  have v (i : ℕ) (t : ℝ) (w : |t-(0+i*(h:ℝ))|≤h) :
      ‖f t-embedQ (u (i*h))‖≤L*h+h := by
    apply trackStep c l
    simpa using w
  have a := leftError c.cont (by exact_mod_cast p.le : 0≤(h:ℝ)) v m
  rw [e,zero_add,mul_one] at a
  rw [zeroCoeff,meanQ,leftEmbed]
  exact a

theorem meanSizes (c : Tracks M L h f u) (p : 0<h)
    {m : ℕ} (e : (m:ℝ)*h=1) :
    ‖coefficient f 0‖≤M ∧ ‖embedQ (meanQ h m u)‖≤M := by
  constructor
  · rw [zeroCoeff]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=f) (a:=(0:ℝ)) (b:=1) (C:=M) (fun t _ => c.size t)
  rw [meanQ,leftEmbed]
  apply (norm_sum_le _ _).trans
  have a : 0≤(h:ℝ) := by exact_mod_cast p.le
  apply le_trans (b:=∑ _i ∈ range m, (h:ℝ)*M)
  · apply sum_le_sum
    intro i _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg a]
    exact mul_le_mul_of_nonneg_left (c.bound _) a
  · rw [sum_const,card_range,nsmul_eq_mul,←mul_assoc,e,one_mul]

theorem allFactors {n : ℕ} {R : ℝ} (hm : 0≤M) (hr : 0≤R)
    (x y : Fin n → ℂ) (z w : ℂ) (hz : ‖z‖≤M) (d : ‖z-w‖≤R)
    (hx : ∀ i, ‖x i‖≤M) (hy : ∀ i, ‖y i‖≤M) (e : ∀ i, ‖x i-y i‖≤R) :
    ‖(∏ i, x i)*z-(∏ i, y i)*w‖≤(n+1:ℝ)*M^n*R := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((∏ i, y i)*z) _).trans
  apply le_trans (add_le_add (productDifference hm hr x y z hz hx hy e) le_rfl)
  rw [←mul_sub,norm_mul,norm_prod]
  have q : (∏ i, ‖y i‖)≤M^n := by
    simpa using prod_le_prod₀ (s:=univ) (f:=fun i => ‖y i‖) (g:=fun _ => M)
      (fun _ _ => norm_nonneg _) (fun i _ => hy i)
  linarith only [mul_le_mul q d (norm_nonneg _) (by positivity)]

#print axioms trackStep
#print axioms meanError
#print axioms meanSizes
#print axioms allFactors
end BoxCount
