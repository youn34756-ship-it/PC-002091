import LatticeSamples

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d R k : ℕ} {M N δ : ℝ}


def clipped (R : ℕ) (a : Site d → ℂ) (z : Site d) :=
  if z∈sites d R then a z else 0

theorem clipStep {a b : Site d → ℂ} {E : ℝ} (h : ∀ z, ‖a z-b z‖≤E)
    (u : Site d) (k : ℕ) (z : Site d) :
    ‖delta u a k z-delta u b k z‖≤2^k*E := by
  induction k generalizing z with
  | zero => simpa only [delta,pow_zero,one_mul] using h z
  | succ k ih =>
    rw [delta,delta,sub_sub_sub_comm,pow_succ]
    apply (norm_sub_le _ _).trans
    linarith only [ih (z+u),ih z]

theorem clipSupport (a : Site d → ℂ) {u : Site d} (h : u∈sites d 1)
    (k : ℕ) {z : Site d} (w : z∉sites d (R+k)) : delta u (clipped R a) k z=0 := by
  induction k generalizing z with
  | zero => exact ite_eq_right w
  | succ k ih =>
    have p : ((R+(k+1):ℕ):ℝ)<‖liftSite z‖ := lt_of_not_ge (mt insideSample w)
    have v : ‖liftSite u‖≤1 := by simpa using sampleNorm h
    have e := norm_sub_le (liftSite (z+u)) (liftSite u)
    rw [liftAdd,add_sub_cancel_right] at e
    rw [←liftAdd] at e
    push_cast at p
    have s : z∉sites d (R+k) := by
      intro q;have r := sampleNorm q;push_cast at r;linarith
    have t : z+u∉sites d (R+k) := by
      intro q;have r := sampleNorm q;push_cast at r;linarith
    rw [delta,ih t,ih s,sub_self]

theorem outsideDecay (f : Weight d) (D k : ℕ) {δ : ℝ} (e : δ*D=1) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℝ, 1≤N → ∀ M : ℝ, N≤M → M≤2*N →
      ∀ z ∉ sites d (radius N δ), ‖sample f M z‖ ≤ C*(1/N)^k := by
  obtain ⟨C,c,t⟩ := sampleTail f (D*k)
  refine ⟨C*2^(D*k),by positivity,?_⟩
  intro N h M lo hi z hz
  have p : 0<N := by linarith
  have m := p.trans_le lo
  have a : N*N^δ ≤ ‖liftSite z‖ :=
    (Nat.le_ceil _).trans (le_of_lt (lt_of_not_ge (mt insideSample hz)))
  have b := (t M m z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ m.le hi (D*k)) c.le)
  have q := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a (D*k))
    (norm_nonneg (sample f M z))).trans b
  rw [mul_pow N,mul_pow (2:ℝ),pow_mul (N^δ),←Real.rpow_mul_natCast p.le,e,
    Real.rpow_one] at q
  rw [one_div,inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0<N^(D*k))
  linarith only [q]

#print axioms clipStep
#print axioms clipSupport
#print axioms outsideDecay
end BoxCount
