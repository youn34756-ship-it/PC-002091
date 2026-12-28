import LargeCoordinate

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d R k : ℕ} {M N δ : ℝ}


theorem exponentRange (n : ℕ) : 0<smallExponent (n+2) ∧ smallExponent (n+2)≤1/4 := by
  unfold smallExponent
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) ?_⟩
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem cancelFrequency {D J : ℕ} {C Z : ℝ} (p : 0<N) (e : δ*D=1)
    (u : (N^δ/(2*N))^(D*J)*Z≤C*(1/N)^(D*J)) :
    Z*N^J≤C*2^(D*J) := by
  rw [div_pow,pow_mul (N^δ),←Real.rpow_mul_natCast p.le,e,Real.rpow_one,
    mul_pow (2:ℝ),div_pow,one_pow] at u
  field_simp at u
  linarith

theorem highDecay (n : ℕ) (f : Weight d) (J : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℝ, 1≤N → ∀ M : ℝ, N≤M → M≤2*N →
    ∀ v ∈ sites d (radius N (smallExponent (n+2))), v∉sites d (freqLimit n N) →
    ‖boxCoeff (radius N (smallExponent (n+2))) (sample f M) v‖*N^J≤C := by
  let D := exponentDen n
  obtain ⟨C,c,w⟩ := smoothSpectrum f D (D*J) (exponentId n)
  refine ⟨C*2^(D*J),by positivity,?_⟩
  intro N h M lo hi v hv ov
  obtain ⟨u,g,e⟩ := largeDirection h hv ov
  have p : 0<N := by linarith
  have b := Real.one_le_rpow h (exponentRange n).1.le
  have j : N^smallExponent (n+2)≤(N^smallExponent (n+2))^2 := by nlinarith
  apply cancelFrequency p (exponentId n)
  apply le_trans _ (w N h M lo hi u g v)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ((div_le_div_of_nonneg_right j (by positivity)).trans e) _)
    (norm_nonneg _)

theorem wholeCount (n d : ℕ) (h : 1≤N) :
    ((sites d (radius N (smallExponent (n+2)))).card:ℝ)≤
    5^(2*d)*N^(2*(2*d)) := by
  obtain ⟨p,q⟩ := exponentRange n
  have a : 0<N := by linarith
  have e : N^smallExponent (n+2)≤N := by
    simpa using Real.rpow_le_rpow_of_exponent_le h (show smallExponent (n+2)≤1 by linarith)
  have t := (radiusBounds h p q).2.2.2.2.1
  rw [siteSize,←pow_mul,Nat.cast_pow,pow_mul N,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  unfold width
  push_cast
  linarith [mul_le_mul_of_nonneg_left e a.le]

#print axioms exponentRange
#print axioms cancelFrequency
#print axioms highDecay
#print axioms wholeCount
end BoxCount
