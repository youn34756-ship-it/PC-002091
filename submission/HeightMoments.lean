import CappedMoment

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem integralCover {N β : ℝ} (hn : 1≤N) (hb : 0≤β) {l : ℕ} (h : N≤2^l) :
    (∫ x in (0:ℝ)..1, heightTest N β x) ≤
      1+2*(2:ℝ)^β*∑ i ∈ range l, layerRatio β ^ i := by
  have eq : heightTest N β=capped N β (2^l) := by
    funext x;rw [heightTest,capped,min_eq_left ((unitBounds hn x).2.trans h)]
  rw [eq,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  exact capTotal hn hb l

theorem ratioIdentity (β : ℝ) : layerRatio β=2^(β-2) := by
  rw [layerRatio,Real.rpow_sub (by norm_num : (0:ℝ)<2)];norm_num

theorem firstMoment {β : ℝ} (h : 0≤β) (g : β<2) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℝ, 1≤N → (∫ x in (0:ℝ)..1, heightTest N β x) ≤ C := by
  have u : 0<layerRatio β := by unfold layerRatio;positivity
  have v : layerRatio β<1 := by
    rw [ratioIdentity];exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have p : 0<1-layerRatio β := by linarith
  refine ⟨1+2*(2:ℝ)^β*(1/(1-layerRatio β)),by positivity,fun N hn => ?_⟩
  obtain ⟨l,z⟩ := pow_unbounded_of_one_lt N (by norm_num : (1:ℝ)<2)
  apply (integralCover hn h z.le).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ p,mul_comm,mul_neg_geom_sum]
  exact sub_le_self _ (by positivity)

theorem largeMoment {β : ℝ} (g : 2<β) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℝ, 1≤N →
      (∫ x in (0:ℝ)..1, heightTest N β x) ≤ C*N^(β-2) := by
  have h : 0≤β := by linarith
  have b : 0<β-2 := by linarith
  have r : 1<layerRatio β := by
    rw [ratioIdentity];exact Real.one_lt_rpow (by norm_num) b
  have v : 0<layerRatio β-1 := by linarith
  refine ⟨1+2*(2:ℝ)^β*((2:ℝ)^(β-2)/(layerRatio β-1)),by positivity,fun N hn => ?_⟩
  obtain ⟨l,z,w⟩ := exists_nat_pow_near hn (by norm_num : (1:ℝ)<2)
  apply (integralCover hn h w.le).trans
  rw [add_mul,one_mul,mul_assoc (2*(2:ℝ)^β)]
  apply add_le_add (Real.one_le_rpow hn b.le)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ v,geom_sum_mul]
  apply le_trans (sub_le_self _ zero_le_one)
  rw [ratioIdentity,←Real.rpow_mul_natCast (by norm_num),mul_comm (β-2),
    Real.rpow_natCast_mul (by norm_num),pow_succ,mul_comm _ (2:ℝ),Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) z b.le) (by positivity)

theorem secondMoment {δ : ℝ} (h : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℝ, 1≤N →
      (∫ x in (0:ℝ)..1, (heightTest N (1+δ) x)^2) ≤ C*N^(2*δ) := by
  obtain ⟨C,p,t⟩ := largeMoment (show 2<(1+δ)*2 by linarith)
  refine ⟨C,p,fun N hn => ?_⟩
  have f (x : ℝ) : (heightTest N (1+δ) x)^2=heightTest N ((1+δ)*2) x := by
    rw [heightTest,heightTest,←Real.rpow_mul_natCast (unitBounds hn x).1.le];norm_num
  simp_rw [f]
  have k := t N hn
  rw [show (1+δ)*2-2=2*δ by ring] at k
  exact k

#print axioms integralCover
#print axioms ratioIdentity
#print axioms firstMoment
#print axioms largeMoment
#print axioms secondMoment
end BoxCount
