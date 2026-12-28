import GridMajorant

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d R k : ℕ} {M N δ : ℝ}


theorem outsideWeighted (f : Weight d) (D J k : ℕ) {δ : ℝ} (e : δ*D=1) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℝ, 1≤N → ∀ M : ℝ, N≤M → M≤2*N →
      ∀ z ∉ sites d (radius N δ), ‖sample f M z‖*‖liftSite z‖^k*N^J≤C := by
  let P := D*(J+k)
  obtain ⟨C,c,t⟩ := sampleTail f (k+P)
  refine ⟨C*2^(k+P),by positivity,?_⟩
  intro N h M lo hi z hz
  have p : 0<N := by linarith
  have m := p.trans_le lo
  have a : N*N^δ ≤ ‖liftSite z‖ :=
    (Nat.le_ceil _).trans (le_of_lt (lt_of_not_ge (mt insideSample hz)))
  have b := (t M m z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ m.le hi (k+P)) c.le)
  rw [pow_add (‖liftSite z‖),←mul_assoc] at b
  have q := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a P)
    (mul_nonneg (norm_nonneg (sample f M z)) (pow_nonneg (norm_nonneg _) k))).trans b
  have u : (N^δ)^P=N^J*N^k := by
    rw [show P=D*(J+k) from rfl,pow_mul,←Real.rpow_mul_natCast p.le,e,
      Real.rpow_one,pow_add]
  rw [mul_pow N,u,mul_pow (2:ℝ),pow_add N] at q
  apply le_of_mul_le_mul_right _ (by positivity : 0<N^k*N^P)
  linarith only [q]

theorem outsideMajorant (n : ℕ) (f : Weight d) (J : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℝ, 1≤N → ∀ M : ℝ, N≤M → M≤2*N →
      ∀ z ∉ sites d (radius N (smallExponent (n+2))),
        ‖sample f M z‖ ≤ C/N^J*gridMajorant z := by
  obtain ⟨C,c,t⟩ := outsideWeighted f (exponentDen n) J (4*d) (exponentId n)
  refine ⟨C*2^(4*d),by positivity,?_⟩
  intro N h M lo hi z hz
  have p : 0<N := by linarith
  have a := (radiusBounds h (exponentRange n).1 (exponentRange n).2).2.2.1
  have y := gridLower (a.trans (le_of_lt (lt_of_not_ge (mt insideSample hz))))
  have u := mul_le_mul_of_nonneg_left y (norm_nonneg (sample f M z))
  rw [mul_pow (2:ℝ),mul_one] at u
  have b := (le_div_iff₀ (by positivity : 0<N^J)).mpr (t N h M lo hi z hz)
  have r := mul_le_mul_of_nonneg_left b
    (by have := gridPositive z;positivity : 0≤gridMajorant z*2^(4*d))
  rw [mul_div_right_comm]
  linarith only [u,r]

theorem sampleSummable (f : Weight d) (p : 0<M) :
    Summable (fun z => ‖sample f M z‖) := by
  obtain ⟨C,c,t⟩ := sampleTail f (4*d)
  let g (z : Site d) := if z∈sites d 1 then ‖sample f M z‖ else 0
  have e : Summable g := summable_of_ne_finset_zero (s:=sites d 1)
    (fun z u => by simp [g,u])
  have j := (gridSummable d).mul_left (C*M^(4*d)*2^(4*d))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (e.add j)
  intro z
  simp only [g]
  split
  · exact le_add_of_nonneg_right (by have := gridPositive z;positivity)
  · next w =>
    have q : 1≤‖liftSite z‖ := by
      have a := lt_of_not_ge (mt insideSample w)
      simpa using a.le
    have u := mul_le_mul_of_nonneg_left (gridLower q) (norm_nonneg (sample f M z))
    rw [mul_pow (2:ℝ),mul_one] at u
    have r := mul_le_mul_of_nonneg_left (t M p z)
      (by have := gridPositive z;positivity : 0≤gridMajorant z*2^(4*d))
    linarith only [u,r]

#print axioms outsideWeighted
#print axioms outsideMajorant
#print axioms sampleSummable
end BoxCount
