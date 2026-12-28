import InfiniteRays

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n d l : ℕ} {x : Ratios (n+1)} {M N T : ℝ}


def scaleFactor (d : ℕ) (N M : ℝ) := ((N:ℂ)/M)^d

theorem scaleBound (d : ℕ) (p : 0<N) (lo : N≤M) :
    ‖scaleFactor d N M‖≤1 := by
  have m := p.trans_le lo
  rw [scaleFactor,norm_pow,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos p,abs_of_pos m]
  exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ lo m.le)

theorem scaleFinite (a : Site (n+2) → ℂ) (rev : Bool) (t : ℝ) :
    scaleFactor (n+2) (2^l) M * finiteOsc n l a rev x t =
    ((M:ℂ)⁻¹)^(n+2) * arraySum (testRadius n l) a (restrictRay (sector x) rev t) := by
  rw [finiteOsc,scaleFactor,←mul_assoc,←mul_pow]
  push_cast
  rw [div_eq_mul_inv,mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num) : (2:ℂ)^l≠0),one_mul]

theorem seriesError (f : Weight (n+2)) :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℕ, ∀ M : ℝ, 2^l≤M → M≤2*2^l → ∀ rev : Bool, ∀ t : ℝ,
      ‖theta (sector x) f M rev t - diagMean f M -
      scaleFactor (n+2) (2^l) M * finiteOsc n l (sample f M) rev x t‖ ≤ C/((2:ℝ)^l)^(n+1) := by
  obtain ⟨C,c,e⟩ := outsideMajorant n f (n+1)
  let A := ∑' z : Site (n+2), gridMajorant z
  have ha : 0<A := (gridSummable _).tsum_pos (fun z => (gridPositive z).le) 0 (gridPositive _)
  refine ⟨C*2*A,by positivity,?_⟩
  intro l M lo hi rev t
  let N := (2:ℝ)^l
  have h : 1≤N := one_le_pow₀ (by norm_num)
  have p : 0<N := by linarith
  have m := p.trans_le lo
  rw [centeredEq _ _ m,scaleFinite,←mul_sub,norm_mul,norm_pow,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos m]
  apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (h.trans lo)))).trans
  have s := seriesBound f m _ (centeredNorm (sector x) rev t)
  rw [mul_div_right_comm,mul_div_right_comm]
  apply cutSeries _ _ s (by positivity)
  intro z hz
  rw [norm_mul,mul_right_comm _ (2:ℝ)]
  exact mul_le_mul (e N h M lo hi z hz) (centeredNorm _ _ _ _) (norm_nonneg _)
    (by have := gridPositive z;positivity)

#print axioms scaleBound
#print axioms scaleFinite
#print axioms seriesError
end BoxCount
