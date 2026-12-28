import TruncatedGrid

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d R k : ℕ} {M N δ : ℝ}


def spectrum (R : ℕ) (a : Site d → ℂ) (v : Site d) :=
  ∑' z, a z * kernel R v (-z)

theorem shiftSpectrum (R : ℕ) (a : Site d → ℂ) (u v : Site d) :
    spectrum R (fun z => a (z+u)) v=kernel R v u * spectrum R a v := by
  rw [spectrum,spectrum,←(Equiv.addRight u).tsum_eq (fun z => a z * kernel R v (-z)),
    ←tsum_mul_left]
  apply tsum_congr
  intro z
  change a (z+u)*kernel R v (-z) = kernel R v u * (a (z+u)*kernel R v (-(z+u)))
  rw [mul_left_comm,←kernelAdd,show u+ -(z+u)= -z by abel]

theorem deltaSpectrum (R : ℕ) (a : Site d → ℂ) (v : Site d) {u : Site d}
    (h : u∈sites d 1) (k : ℕ) :
    spectrum R (delta u (clipped R a) k) v =
    (kernel R v u-1)^k * (((sites d R).card:ℂ)*boxCoeff R a v) := by
  induction k with
  | zero =>
    have p : ((sites d R).card:ℂ)≠0 := by exact_mod_cast (sitesPositive d R).ne'
    rw [pow_zero,one_mul,boxCoeff,mul_inv_cancel_left₀ p]
    change (∑' z, clipped R a z * kernel R v (-z))=_
    rw [tsum_eq_sum (s:=sites d R) (fun z hz => by simp [clipped,hz])]
    exact sum_congr rfl (fun z hz => by simp [clipped,hz])
  | succ k ih =>
    let b := delta u (clipped R a) k
    have w : Summable (fun z => b z * kernel R v (-z)) := by
      apply summable_of_ne_finset_zero (s:=sites d (R+k))
      intro z hz
      change delta _ _ _ _ * _=0
      rw [clipSupport a h k hz,zero_mul]
    have q : Summable (fun z => b (z+u)*kernel R v (-z)) := by
      have j := (w.comp_injective (Equiv.addRight u).injective).mul_left (kernel R v u)
      apply j.congr
      intro z
      change kernel R v u * (b (z+u)*kernel R v (-(z+u)))=_
      rw [mul_left_comm,←kernelAdd,show u+ -(z+u)= -z by abel]
    change (∑' z, (b (z+u)-b z)*kernel R v (-z))=_
    simp only [sub_mul]
    rw [q.tsum_sub w]
    change spectrum R (fun z => b (z+u)) v - spectrum R b v = _
    rw [shiftSpectrum,←sub_one_mul,pow_succ',mul_assoc,ih]

theorem expandedSize (d R k : ℕ) :
    ((sites d (R+k)).card:ℝ)≤(1+2*(k:ℝ))^(2*d)*(sites d R).card := by
  rw [siteSize,siteSize,←pow_mul,←pow_mul,Nat.cast_pow,Nat.cast_pow,←mul_pow]
  gcongr
  unfold width
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) R]

#print axioms shiftSpectrum
#print axioms deltaSpectrum
#print axioms expandedSize
end BoxCount
