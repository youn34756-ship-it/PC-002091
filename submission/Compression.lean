import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Data.Fintype.EquivFin
open Finset
noncomputable section
namespace BoxCount


variable {ι : Type*}

theorem markovCount (s : Finset ι) (v : ι → ℝ) (u : ℝ)
    (h : ∀ i ∈ s, u ≤ v i) : (s.card : ℝ)*u ≤ ∑ i ∈ s, v i := by
  simpa using (sum_le_sum (s := s) (f := fun _ => u) (g := v) h)

/-- A measured loss at each marked cell bounds the length of its rank. -/
theorem listBound {n cap : ℕ} {u mass : ℝ} (hu : 0 < u)
    (lower : (n : ℝ)*u ≤ mass) (upper : mass ≤ (cap : ℝ)*u) : n ≤ cap := by
  exact_mod_cast le_of_mul_le_mul_right (lower.trans upper) hu

/-- Description by rank within a bounded finite list. -/
theorem unrank {s : Finset ι} (enc : s ≃ Fin s.card) {cap : ℕ} (hc : s.card ≤ cap)
    (i : ι) (hi : i ∈ s) :
    ∃ j : Fin s.card, (j : ℕ) < cap ∧ ((enc.symm j : s) : ι) = i := by
  let j := enc ⟨i,hi⟩
  exact ⟨j, lt_of_lt_of_le j.isLt hc, by simp [j]⟩

/-- Uniform transfer from a discrepancy to the rank of a rational
approximant. The decoder need only exist on valid ranks. -/
theorem noBadCell {s : Finset ι} (enc : s ≃ Fin s.card) {cap : ℕ} {i : ι}
    (hc : s.card ≤ cap) (near simple : ι → Prop)
    (hnear : near i)
    (decode : ∀ j : Fin s.card, j.val < cap → simple (enc.symm j).val)
    (avoid : ∀ a, simple a → ¬ near a) : i ∉ s := by
  intro hi
  obtain ⟨j,hj,he⟩ := unrank enc hc i hi
  exact avoid _ (decode j hj) (he.symm ▸ hnear)

theorem transfer {s : Finset ι} (enc : s ≃ Fin s.card) {cap : ℕ} {i : ι}
    (hc : s.card ≤ cap) (near simple : ι → Prop)
    (hnear : near i)
    (decode : ∀ j : Fin s.card, j.val < cap → simple (enc.symm j).val)
    (avoid : ∀ a, simple a → ¬ near a)
    {value grid est B e : ℝ} (h1 : value ≤ grid + e)
    (h2 : grid ≤ est + e) (tag : B ≤ est → i ∈ s) :
    value < B + 2*e := by
  have h := lt_of_not_ge (fun hz => noBadCell enc hc near simple hnear decode avoid (tag hz))
  linarith

theorem savings {d : ℝ} (hd : 4 ≤ d) :
    1/100 + 11/10*(d/2-1) - (d-2-1/4) + 6/1000 ≤ -(1/2) ∧
    d-2+1/10+1/20 - 2*(d-2-1/4) + 6/1000 ≤ -(1/2) ∧
    d-2-1/4+6/1000 ≤ d-2-1/5 := by
  constructor
  · linarith
  constructor <;> linarith

theorem rankSlack {d B δ k : ℝ} (hb : B = 100*d)
    (he : δ*d = 1/1000) (hk : 0 < k) :
    2*δ*(B*k) < k/2 := by
  rw [hb]
  nlinarith only [hk, congrArg (· * k) he]

#print axioms markovCount
#print axioms listBound
#print axioms unrank
#print axioms noBadCell
#print axioms transfer
#print axioms savings
#print axioms rankSlack
end BoxCount
