import BoxFamily.Explicit
open BoxCount Finset Filter
noncomputable section
namespace PCBoxes
set_option maxHeartbeats 800000
attribute [local irreducible] active points spanN width child
open scoped Classical
variable {n : ℕ}

def rBase (D : ℕ) : ℕ := 2^width D

theorem radix_cast (D : ℕ) : (rBase D:ℝ) = radix D := by
  unfold rBase radix
  push_cast
  rfl

theorem evenBase (D : ℕ) : ∃ z : ℤ, (z:ℝ) = radix D / 2 := by
  refine ⟨64 * (spanN D : ℤ),?_⟩
  push_cast
  rw [radix_eq]
  ring

theorem integerCenters (n : ℕ) (bits : ℕ → Bool) (s : ℕ) (i : Fin (n+1)) :
    ∃ z : ℤ, (z:ℝ) = radix (n+1)^s * orbit n bits s i := by
  have pp := follows n bits
  induction s with
  | zero => exact ⟨2,by rw [pp.1];simp⟩
  | succ s ih =>
    let X := orbit n bits
    let R := radix (n+1)
    have v : 0 < R := by unfold R;linarith [radix_big (n+1)]
    obtain ⟨z,hz⟩ := ih
    obtain ⟨j,step⟩ := pp.2 s
    obtain ⟨w,hw⟩ := evenBase (n+1)
    have a : ∃ u : ℤ, (u:ℝ) = R^(s+1)*anchor s (X s) i := by
      unfold anchor
      split
      · refine ⟨(rBase (n+1):ℤ)*z - w,?_⟩
        push_cast
        rw [radix_cast,hz,hw]
        unfold rad
        change R*(R^s*X s i)-R/2 = R^(s+1)*(X s i - 1/R^s/2)
        rw [pow_succ]
        field_simp

      · refine ⟨(rBase (n+1):ℤ)*z + w,?_⟩
        push_cast
        rw [radix_cast,hz,hw]
        unfold rad
        change R*(R^s*X s i)+R/2 = R^(s+1)*(X s i + 1/R^s/2)
        rw [pow_succ]
        field_simp

    have b : ∃ u : ℤ, (u:ℝ) = R^(s+1)*target s (X s) i := by
      obtain ⟨z',e'⟩ := a
      have q : ((16 * (spanN (n+1):ℤ) : ℤ) : ℝ) = R/8 := by
        push_cast
        unfold R
        rw [radix_eq]
        ring
      have mul : R^(s+1)*(rad (n+1) s/8) = R/8 := by
        change R^(s+1)*(1/R^s/8) = _
        rw [pow_succ]
        field_simp
      unfold target shift
      rw [mul_add]
      split
      · exact ⟨z'+16*(spanN (n+1):ℤ), by rw [Int.cast_add,e',q,mul]⟩
      · exact ⟨z'-16*(spanN (n+1):ℤ), by rw [Int.cast_sub,e',q,mul_neg,mul];ring⟩
    obtain ⟨u,hu⟩ := b
    refine ⟨u + 8*((j i).val:ℤ),?_⟩
    push_cast
    rw [hu,step]
    unfold child rad
    change R^(s+1)*target s (X s) i + 8*((j i).val:ℝ) =
      R^(s+1)*(target s (X s) i+8*((j i).val:ℝ)*(1/R^(s+1)))
    field_simp

theorem step_eq (n : ℕ) (bits : ℕ → Bool) (s : ℕ) :
    orbit n bits (s+1) = child s (orbit n bits s)
      (selectDigit s _ (run n bits s).property (bits s)) := by
  unfold orbit
  rw [run]

theorem common {a b : ℕ → Bool} (s : ℕ) (h : ∀ j < s, a j = b j) :
    orbit n a s = orbit n b s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have e := ih (fun j l => h j (by omega))
    have t : run n a s = run n b s := Subtype.ext e
    rw [step_eq,step_eq]
    unfold orbit
    rw [t,h s (by omega)]

theorem distinct (n : ℕ) : Function.Injective (exampleRatios n) := by
  intro a b eq
  funext s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have e := common (n:=n) s ih
    have t : run n a s = run n b s := Subtype.ext e
    have f (c : ℕ → Bool) (hc : run n c s = run n b s) (he : exampleRatios n c = exampleRatios n b) :
        shadow (s+1) (child s (orbit n b s) (selectDigit s _ (run n b s).property (c s)))
          (exampleRatios n b) := by
      intro i
      rw [←he,abs_sub_comm]
      have u := encloses (follows n c) i (s+1)
      rw [step_eq] at u
      change |exampleRatios n c i-child s (run n c s).val (selectDigit s _ (run n c s).property (c s)) i| ≤ _ at u
      rw [hc] at u
      exact u.trans (by linarith [rad_pos (n+1) (s+1)])
    have j := shadow_unique _ _ _ _ _ (f a t eq) (f b rfl rfl)
    have u := different s _ (run n b s).property
    cases ha : a s <;> cases hb : b s <;> rw [ha,hb] at j <;> first | exact (u j).elim | exact (u j.symm).elim

#print axioms radix_cast
#print axioms evenBase
#print axioms integerCenters
#print axioms step_eq
#print axioms common
#print axioms distinct
end PCBoxes
