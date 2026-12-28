import CellSize

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {A : ℝ}

theorem countBad (hn : 2≤n) (hA : 0<A) :
    ∃ C : ℕ, ∀ l : ℕ, ∀ P : Finset (Fin (n+1) → ℤ),
      (∀ p ∈ P, gridCell (meshBlock (n+1)*l) p ⊆ ratioBox A (n+1) ∩ badAt n l) →
      P.card * 2^(l/2) ≤ 2^((n+1)*(meshBlock (n+1)*l)+C) := by
  obtain ⟨D,_,t⟩ := dyadicTail hn hA
  obtain ⟨C,c⟩ := pow_unbounded_of_one_lt D (by norm_num : (1:ℝ)<2)
  refine ⟨C,?_⟩
  intro l P u
  have e := (mul_le_mul_of_nonneg_right (gridPacking u) (by positivity :
    0≤(2:ℝ)^(l/2))).trans ((t l).trans c.le)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm ((2:ℝ)^C),←pow_add] at e
  exact_mod_cast e

theorem listCount (hn : 2≤n) (hA : 0<A) {L : ℕ → List (Fin (n+1) → ℤ)}
    (u : ∀ᶠ l in atTop, let k := meshBlock (n+1)*l; (L k).Nodup ∧ ∀ p ∈ L k,
                            gridCell k p ⊆ ratioBox A (n+1) ∩ badAt n l) :
    ∃ C : ℕ, ∀ᶠ l in atTop,
      (L (meshBlock (n+1)*l)).length * 2^(l/2) ≤ 2^((n+1)*(meshBlock (n+1)*l)+C) := by
  obtain ⟨C,t⟩ := countBad hn hA
  refine ⟨C,?_⟩
  filter_upwards [u] with l h
  let k := meshBlock (n+1)*l
  have e := t l (L k).toFinset (fun p hp => h.2 p (List.mem_toFinset.mp hp))
  rw [List.toFinset_card_of_nodup h.1] at e
  exact e

#print axioms countBad
#print axioms listCount
end BoxCount
