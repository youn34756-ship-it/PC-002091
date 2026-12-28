import RatioCover

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

open scoped Topology

variable {D : ℕ}

def holeCost (d : Decoder D) (s : ℝ) (k : ℕ) : ENNReal :=
  ∑' i, Metric.ediam (hole d k i) ^ s

theorem holeSummable (d : Decoder D) (p : 0<D) {s : ℝ} (a : 0≤s) (e : exceptionalOrder D<s) :
    (∑' k, holeCost d s k) ≠ ⊤ := by
  have b : (2:ℝ)^(exceptionalOrder D-s)<1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have q := (summable_geometric_of_lt_one (by positivity) b).mul_left ((2:ℝ)^((1:ℝ)+s))
  apply ne_top_of_le_ne_top q.tsum_ofReal_ne_top
  apply ENNReal.tsum_le_tsum
  intro k
  apply le_trans _ (ENNReal.ofReal_le_ofReal (geoRpow p s k))
  rw [holeCost,tsum_fintype,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    ←nsmul_eq_mul,←Finset.card_univ]
  apply sum_le_card_nsmul
  intro i _
  rw [←ENNReal.ofReal_rpow_of_nonneg (by positivity) a]
  exact ENNReal.rpow_le_rpow (holeDiam d k i) a

theorem thinDecoder (d : Decoder D) (p : 0<D) {s : ℝ} (a : 0≤s) (e : exceptionalOrder D<s) :
    Measure.hausdorffMeasure s {x | ¬restricted d x}=0 := by
  have l : Tendsto (fun k : ℕ => ENNReal.ofReal (2/(2:ℝ)^k)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_div_atTop 2)
  have h (m : ℕ) (i : Σ k : ℕ, Programs D (k+m)) :
      Metric.ediam (hole d (i.1+m) i.2)≤ENNReal.ofReal (2/(2:ℝ)^m) := by
    apply (holeDiam d _ _).trans
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  have v := Measure.hausdorffMeasure_le_liminf_tsum s {x | ¬restricted d x} _ l
    (fun m (i : Σ k : ℕ, Programs D (k+m)) => hole d (i.1+m) i.2)
    (Eventually.of_forall h) (Eventually.of_forall (holeCover d))
  have j (m : ℕ) :
      (∑' i : Σ k : ℕ, Programs D (k+m), Metric.ediam (hole d (i.1+m) i.2)^s)
        = ∑' k, holeCost d s (k+m) :=
    ENNReal.tsum_sigma (fun k (i : Programs D (k+m)) => Metric.ediam (hole d (k+m) i)^s)
  simp_rw [j] at v
  rw [(ENNReal.tendsto_sum_nat_add _ (holeSummable d p a e)).liminf_eq] at v
  exact le_antisymm v bot_le

#print axioms holeSummable
#print axioms thinDecoder
end BoxCount
