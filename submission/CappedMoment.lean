import Excursion

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def capped (N β Y s : ℝ) := (min (latticeMax N s) Y)^β

theorem cappedIntegral {N β Y : ℝ} (hn : 1≤N) (hY : 0<Y) :
    Integrable (capped N β Y) periodMeasure := by
  have p : 0<N := by linarith
  have f : Continuous (capped N β Y) := ((maxContinuous p).min continuous_const).rpow_const
    (fun x => .inl (lt_min (unitBounds hn x).1 hY).ne')
  exact f.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem capBase {N β : ℝ} (hn : 1≤N) (hb : 0≤β) :
    (∫ x, capped N β 1 x ∂periodMeasure) ≤ 1 := by
  have one : (∫ _ : ℝ, (1:ℝ) ∂periodMeasure)=1 := by
    simp [periodMeasure,integral_const,measureReal_def,Real.volume_Ioc]
  apply le_trans _ one.le
  apply integral_mono (cappedIntegral hn (by norm_num)) (integrable_const _)
  intro x
  change (min (latticeMax N x) 1)^β ≤ (1:ℝ)
  simpa only [Real.one_rpow] using Real.rpow_le_rpow
    (le_min (unitBounds hn x).1.le (by norm_num : (0:ℝ)≤1)) (min_le_right _ _) hb

theorem capIncrement {N β Y : ℝ} (hn : 1≤N) (hy : 1≤Y) (hb : 0≤β) :
    (∫ x, capped N β (Y*2) x ∂periodMeasure) ≤
      (∫ x, capped N β Y x ∂periodMeasure) + 2/Y^2 * ((Y*2)^β) := by
  have p : 0<N := by linarith
  have y : 0<Y := by linarith
  have m := excursionMeasurable p Y
  have t := cappedIntegral (β:=β) hn y
  have v := (integrable_const (μ:=periodMeasure) ((Y*2)^β)).indicator m
  apply (integral_mono_ae (cappedIntegral hn (by positivity : 0<Y*2)) (t.add v) ?_).trans
  · simp only [Pi.add_apply,integral_add t v,integral_indicator_const _ m,smul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (excursion_bound hn hy) (by positivity))
  · have ae : ∀ᵐ x ∂periodMeasure, x∈Set.Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [ae] with x hx
    have a := (unitBounds hn x).1
    rw [Pi.add_apply]
    by_cases e : Y<latticeMax N x
    · rw [Set.indicator_of_mem (show x∈excursion N Y from ⟨hx,e⟩)]
      apply le_add_of_nonneg_of_le
      · exact Real.rpow_nonneg (le_min a.le y.le) _
      · exact Real.rpow_le_rpow (le_min a.le (by positivity)) (min_le_right _ _) hb
    · rw [Set.indicator_of_notMem (show x∉excursion N Y from fun h => e h.2),add_zero]
      unfold capped
      rw [min_eq_left (by linarith : latticeMax N x≤Y*2),min_eq_left (le_of_not_gt e)]

def layerRatio (β : ℝ) := (2:ℝ)^β/4

theorem capTotal {N β : ℝ} (hn : 1≤N) (hb : 0≤β) (l : ℕ) :
    (∫ x, capped N β (2^l) x ∂periodMeasure) ≤
      1+2*(2:ℝ)^β*∑ i ∈ range l, layerRatio β ^ i := by
  induction l with
  | zero => simpa using capBase hn hb
  | succ l ih =>
    have g := (capIncrement hn (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=l)) hb).trans
      (add_le_add_left ih _)
    rw [pow_succ,sum_range_succ]
    apply g.trans
    rw [layerRatio,div_pow,Real.mul_rpow (by positivity) (by norm_num),
      ←Real.rpow_natCast_mul (by norm_num),mul_comm (l:ℝ) β,Real.rpow_mul_natCast (by norm_num)]
    rw [show ((2:ℝ)^l)^2=4^l by rw [pow_right_comm];norm_num]
    exact le_of_eq (by ring)

#print axioms cappedIntegral
#print axioms capBase
#print axioms capIncrement
#print axioms capTotal
end BoxCount
