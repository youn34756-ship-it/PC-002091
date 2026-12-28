import RootTail

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem completeSeries {f : ℝ → ℂ} (p : Function.Periodic f 1) (c : Continuous f)
    {A : ℝ} (ha : 0≤A) (lip : ∀ s t, ‖f s-f t‖≤A*|s-t|)
    {K : ℕ} (h : 1≤K) :
    Summable (weightedTerm f) ∧
    (∑' n : ℤ, weightedTerm f n) ≤ (∑ n ∈ window K, weightedTerm f n)+A*(Real.sqrt K)⁻¹ := by
  have b (S : Finset ℤ) : ∑ n ∈ S, weightedTerm f n ≤
      (∑ n ∈ window K, weightedTerm f n)+A*(Real.sqrt K)⁻¹ := by
    let L := K+S.sup Int.natAbs
    have e : S⊆window L := by
      intro n hn
      have z : n.natAbs ≤ S.sup Int.natAbs := le_sup hn
      exact mem_Icc.mpr (by unfold L;omega)
    apply le_trans (sum_le_sum_of_subset_of_nonneg e (fun i _ _ => term_pos f i))
    apply le_trans _ (sumTail p c ha lip h L (by unfold L;omega))
    exact le_add_of_nonneg_right (by positivity)
  exact ⟨summable_of_sum_le (term_pos f) b,Real.tsum_le_of_sum_le (term_pos f) b⟩

def testCut (N : ℝ) := ⌈N^8⌉₊

theorem cut_bounds {N : ℝ} (hn : 1≤N) :
    1≤testCut N ∧ N^4≤Real.sqrt (testCut N) ∧
    1+Real.log (testCut N) ≤ 10*(1+Real.log N) := by
  have h : 0<N := by linarith
  have b : N^8 ≤ (testCut N:ℝ) := Nat.le_ceil _
  have z := one_le_pow₀ hn (n:=8)
  have v : (testCut N:ℝ) ≤ 2*N^8 := by
    have := Nat.ceil_lt_add_one (show 0≤N^8 by positivity)
    unfold testCut;linarith
  have u : (1:ℝ) ≤ testCut N := z.trans b
  refine ⟨by exact_mod_cast u,(Real.le_sqrt (by positivity) (by positivity)).mpr ?_,?_⟩
  · convert b using 1;ring
  · have t := Real.log_le_log (by linarith) v
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at t
    push_cast at t
    linarith [Real.log_nonneg hn,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem weightedFull {f : ℝ → ℂ} (p : Function.Periodic f 1) (c : Continuous f)
    {N L : ℝ} (hn : 1≤N) (hl : 0≤L) (lip : ∀ s t, ‖f s-f t‖≤L*N^4*|s-t|)
    (m : MemLp f 2 periodMeasure) :
    Summable (weightedTerm f) ∧
    (∑' n : ℤ, weightedTerm f n)^2 ≤
      40*(∫ x in (0:ℝ)..1, ‖f x‖^2)*(1+Real.log N)+2*L^2 := by
  have h : 0<N := by linarith
  obtain ⟨a,b,d⟩ := cut_bounds hn
  obtain ⟨sum,u⟩ := completeSeries p c (by positivity) lip a
  refine ⟨sum,?_⟩
  let X := ∑ n ∈ window (testCut N), weightedTerm f n
  let I := ∫ x in (0:ℝ)..1, ‖f x‖^2
  have ip : 0≤I := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have w : X^2 ≤ I*(2*(1+Real.log (testCut N))) := weightedEstimate (testCut N) m
  have v : L*N^4*(Real.sqrt (testCut N))⁻¹≤L := by
    rw [←div_eq_mul_inv,div_le_iff₀ (lt_of_lt_of_le (by positivity) b)]
    gcongr
  have j : (∑' n : ℤ, weightedTerm f n) ≤ X+L := u.trans (add_le_add le_rfl v)
  have z := pow_le_pow_left₀ (tsum_nonneg (term_pos f)) j 2
  change _ ≤ 40*I*(1+Real.log N)+_
  linarith only [z,w,mul_le_mul_of_nonneg_left d ip,sq_nonneg (X-L)]

#print axioms completeSeries
#print axioms cut_bounds
#print axioms weightedFull
end BoxCount
