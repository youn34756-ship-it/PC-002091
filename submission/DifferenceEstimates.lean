import DifferenceTransform

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d R k : ℕ} {M N δ : ℝ}


theorem deltaCoeff {a : Site d → ℂ} {u : Site d} (h : u∈sites d 1)
    {E : ℝ} (he : 0≤E) (e : ∀ z, ‖delta u (clipped R a) k z‖≤E) (v : Site d) :
    ‖kernel R v u-1‖^k * ‖boxCoeff R a v‖ ≤ (1+2*(k:ℝ))^(2*d)*E := by
  have p : 0<((sites d R).card:ℝ) := by exact_mod_cast sitesPositive d R
  have t := congrArg norm (deltaSpectrum R a v h k)
  simp only [norm_mul,norm_pow,Complex.norm_natCast] at t
  apply le_of_mul_le_mul_left _ p
  rw [←mul_assoc,mul_comm _ (‖kernel R v u-1‖^k),mul_assoc,←t,spectrum,
    tsum_eq_sum (s:=sites d (R+k)) (fun z hz => by rw [clipSupport a h k hz,zero_mul])]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=((sites d (R+k)).card:ℝ)*E)
  · rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro z _
    rw [norm_mul,kernelNorm,mul_one]
    exact e z
  · linarith only [mul_le_mul_of_nonneg_right (expandedSize d R k) he]

theorem deltaUniform (f : Weight d) (D k : ℕ) {δ : ℝ} (e : δ*D=1) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℝ, 1≤N → ∀ M : ℝ, N≤M → M≤2*N →
      ∀ u ∈ sites d 1, ∀ z,
      ‖delta u (clipped (radius N δ) (sample f M)) k z‖≤C*(1/N)^k := by
  obtain ⟨A,a,t⟩ := sampleSmooth f k
  obtain ⟨B,b,r⟩ := outsideDecay f D k e
  refine ⟨2^k*B+A,by positivity,?_⟩
  intro N h M lo hi u hu z
  have p : 0<N := by linarith
  have m : 0<M := by linarith
  have j : ∀ q, ‖clipped (radius N δ) (sample f M) q-sample f M q‖≤B*(1/N)^k := by
    intro q
    unfold clipped
    split
    · rw [sub_self,norm_zero];positivity
    · next w => rw [zero_sub,norm_neg];exact r N h M lo hi q w
  have y := (t M (by linarith) u hu z).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le p lo) k) a.le)
  have v := clipStep j u k z
  apply (norm_le_norm_sub_add _ (delta u (sample f M) k z)).trans
  rw [add_mul,mul_assoc]
  exact add_le_add v y

theorem smoothSpectrum (f : Weight d) (D k : ℕ) {δ : ℝ} (e : δ*D=1) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℝ, 1≤N → ∀ M : ℝ, N≤M → M≤2*N →
      ∀ u ∈ sites d 1, ∀ v,
      ‖kernel (radius N δ) v u-1‖^k*‖boxCoeff (radius N δ) (sample f M) v‖≤C*(1/N)^k := by
  obtain ⟨C,c,w⟩ := deltaUniform f D k e
  refine ⟨(1+2*(k:ℝ))^(2*d)*C,by positivity,?_⟩
  intro N h M lo hi u hu v
  have p : 0<N := by linarith
  rw [mul_assoc]
  exact deltaCoeff hu (by positivity) (w N h M lo hi u hu) v

#print axioms deltaCoeff
#print axioms deltaUniform
#print axioms smoothSpectrum
end BoxCount
