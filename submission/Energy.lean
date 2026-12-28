import PeriodicModes

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def bands (R : ℕ) := Icc (-(R:ℤ)^2) ((R:ℤ)^2)

theorem range_frequency {R : ℕ} {z : ModePair} (h : z ∈ squarePairs R) :
    frequency z ∈ bands R := by
  simp only [squarePairs,mem_product,mem_Icc] at h
  have a : z.1^2≤(R:ℤ)^2 := sq_le_sq' h.1.1 h.1.2
  have b : z.2^2≤(R:ℤ)^2 := sq_le_sq' h.2.1 h.2.2
  exact mem_Icc.mpr ⟨by unfold frequency;linarith [sq_nonneg z.1],
    by unfold frequency;linarith [sq_nonneg z.2]⟩

theorem outsideBands (R : ℕ) (a : ModePair → ℂ) {n : ℤ} (h : n ∉ bands R) :
    coefficient (poly (squarePairs R) a) n=0 := by
  rw [poly_coeff]
  rw [filter_eq_empty_iff.mpr (show ∀ z ∈ squarePairs R, ¬ frequency z = n from
    fun _ hz e => h (e ▸ range_frequency hz)),sum_empty]

theorem polyBound {I : Finset ModePair} {a : ModePair → ℂ} {A : ℝ}
    (ha : ∀ z ∈ I, ‖a z‖≤A) (x : ℝ) : ‖poly I a x‖ ≤ I.card*A := by
  unfold poly
  apply (norm_sum_le _ _).trans
  simpa using (sum_le_sum (s:=I) (f:=fun z => ‖a z*wave (frequency z) x‖)
    (g:=fun _ => A) (fun z hz => by rw [norm_mul,norm_wave,mul_one];exact ha _ hz))

theorem coeffBound {I : Finset ModePair} {a : ModePair → ℂ} {A : ℝ}
    (ha : ∀ z ∈ I, ‖a z‖≤A) (n : ℤ) : ‖coefficient (poly I a) n‖ ≤ multiplicity I n*A := by
  rw [poly_coeff]
  apply (norm_sum_le _ _).trans
  simpa [multiplicity] using (sum_le_sum (s:={z ∈ I | frequency z=n}) (f:=fun z => ‖a z‖)
    (g:=fun _ => A) (fun z hz => ha _ (mem_filter.mp hz).1))

theorem boxParseval {R : ℕ} {a : ModePair → ℂ} {A : ℝ}
    (ha : ∀ z ∈ squarePairs R, ‖a z‖≤A) :
    (∫ x in (0:ℝ)..1, ‖poly (squarePairs R) a x‖^2) =
      ∑ n ∈ bands R, ‖coefficient (poly (squarePairs R) a) n‖^2 := by
  have mem : MemLp (poly (squarePairs R) a) 2 (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    MemLp.of_bound (poly_cont _ _).aestronglyMeasurable _ (ae_of_all _ (polyBound ha))
  have p := tsum_sq_fourierCoeffOn (by norm_num : (0:ℝ)<1) mem
  simp only [sub_zero,inv_one,one_smul] at p
  rw [←p]
  apply tsum_eq_sum
  intro n h
  change ‖coefficient _ n‖^2=0
  simp [outsideBands R a h]

theorem countSquares {R : ℕ} {H : ℝ} (pos : 0≤H)
    (h : ∀ n ∈ bands R, n≠0 → (multiplicity (squarePairs R) n:ℝ)≤H) :
    ∑ n ∈ bands R, (multiplicity (squarePairs R) n:ℝ)^2 ≤
      (4+H)*(2*(R:ℝ)+1)^2 := by
  let J := (bands R).erase 0
  have u : (0:ℤ)∈bands R := mem_Icc.mpr ⟨by linarith [sq_nonneg (R:ℤ)],sq_nonneg _⟩
  have c : ∑ n ∈ J, (multiplicity (squarePairs R) n:ℝ) ≤ (2*(R:ℝ)+1)^2 := by
    have t : ∑ n ∈ J, multiplicity (squarePairs R) n ≤ (2*R+1)^2 := by
      unfold multiplicity
      rw [sum_card_fiberwise_eq_card_filter,←squareSize R]
      exact card_filter_le _ _
    exact_mod_cast t
  have b := sumEnergy J (fun n => (multiplicity (squarePairs R) n:ℝ)) H
    (fun n hn => ⟨by positivity,h n (mem_erase.mp hn).2 (mem_erase.mp hn).1⟩)
  have w : (multiplicity (squarePairs R) 0:ℝ) ≤ 2*(2*(R:ℝ)+1) := by exact_mod_cast zeroModes R
  rw [←add_sum_erase _ _ u]
  have t := pow_le_pow_left₀ (by positivity) w 2
  have y := b.trans (mul_le_mul_of_nonneg_left c pos)
  unfold J at y
  linarith

#print axioms range_frequency
#print axioms outsideBands
#print axioms polyBound
#print axioms coeffBound
#print axioms boxParseval
#print axioms countSquares
end BoxCount
