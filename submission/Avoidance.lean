import Descriptions

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

structure Approximation (D k : ℕ) where
  numerator : Fin D → ℤ
  denominator : ℕ
  lower : 2^k ≤ denominator
  upper : denominator < 2^(k+1)

abbrev RatioPoint (D : ℕ) := Fin D → ℝ

variable {D k : ℕ}

def forbidden (a : Approximation D k) : Set (RatioPoint D) :=
  {x | ∀ i, |x i - (a.numerator i:ℝ)/a.denominator| < 1/(a.denominator:ℝ)}

theorem cubeMeasure (a : Approximation D k) :
    volume (forbidden a) ≤ ENNReal.ofReal ((2/(2:ℝ)^k)^D) := by
  let y (i : Fin D) := (a.numerator i:ℝ)/a.denominator
  let r := 1/(a.denominator:ℝ)
  let C (i : Fin D) := Set.Ioo (y i-r) (y i+r)
  have sub : forbidden a ⊆ Set.univ.pi C := by
    intro x hx i _
    have ⟨lo,hi⟩ := abs_lt.mp (show |x i-y i|<r from hx i)
    exact ⟨by linarith,by linarith⟩
  apply le_trans (measure_mono sub)
  rw [volume_pi_pi]
  have w (i : Fin D) : volume (C i) = ENNReal.ofReal (2/(a.denominator:ℝ)) := by
    dsimp only [C,r]
    rw [Real.volume_Ioo];congr 1;ring
  simp only [w,prod_const,card_univ,Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]
  have b : (2:ℝ)^k≤a.denominator := by exact_mod_cast a.lower
  gcongr

abbrev Decoder (D : ℕ) := ∀ k, Programs D k → Option (Approximation D k)

def failedTest (d : Decoder D) (k : ℕ) : Set (RatioPoint D) :=
  ⋃ i : Programs D k, match d k i with
    | none => ∅
    | some a => forbidden a

def restricted (d : Decoder D) (x : RatioPoint D) : Prop :=
  ∀ᶠ k in atTop, ∀ i a, d k i=some a →
    ∃ j, 1/(a.denominator:ℝ) ≤ |x j-(a.numerator j:ℝ)/a.denominator|

theorem badMeasure (d : Decoder D) (hD : 0<D) (k : ℕ) :
    volume (failedTest d k) ≤ ENNReal.ofReal ((2:ℝ)^(D+1)*decayRate D^k) := by
  unfold failedTest
  refine (measure_iUnion_fintype_le volume _).trans ?_
  apply le_trans _ (ENNReal.ofReal_le_ofReal (geometric_cost hD k))
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  rw [←nsmul_eq_mul,←Finset.card_univ]
  apply sum_le_card_nsmul
  intro i _
  cases d k i with
  | none => simp
  | some a => exact cubeMeasure a

theorem fullMeasure (d : Decoder D) (hD : 0<D) :
    ∀ᵐ x ∂volume, restricted d x := by
  have p : 0<block D := by unfold block;omega
  have h : decayRate D < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have b : 0≤decayRate D := by unfold decayRate;positivity
  have sum := (summable_geometric_of_lt_one b h).mul_left ((2:ℝ)^(D+1))
  have bound := ne_top_of_le_ne_top sum.tsum_ofReal_ne_top
    (ENNReal.tsum_le_tsum (badMeasure d hD))
  filter_upwards [ae_eventually_notMem bound] with x hx
  filter_upwards [hx] with k hk
  intro i a e
  by_contra! g
  apply hk
  apply Set.mem_iUnion.mpr
  exact ⟨i,by rw [e];exact g⟩

#print axioms cubeMeasure
#print axioms badMeasure
#print axioms fullMeasure
end BoxCount
