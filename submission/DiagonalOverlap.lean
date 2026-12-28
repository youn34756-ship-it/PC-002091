import DiagonalBox

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n d l : ℕ} {x : Ratios (n+1)} {M N T L : ℝ}

open scoped FourierTransform


theorem powerUnit (hn : 2≤n) (h : 1≤N) : 1≤escapePower n N := by
  have : (2:ℝ)≤n := by exact_mod_cast hn
  exact Real.one_le_rpow h (by linarith)

theorem diagCost (hn : 2≤n) (f : Weight (n+2)) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℝ, 1≤N → ∀ M : ℝ, N≤M → M≤2*N →
      ‖diagMean f M‖ ≤ C*escapePower n N := by
  obtain ⟨A,a,i⟩ := diagBox n f
  obtain ⟨B,b,j⟩ := outsideMajorant n f 0
  let G := ∑' z : Site (n+2), gridMajorant z
  have g : 0<G := (gridSummable _).tsum_pos (fun z => (gridPositive z).le) 0 (gridPositive _)
  refine ⟨B*G+A,by positivity,?_⟩
  intro N h M lo hi
  have m : 0<M := by linarith
  let R := radius N (smallExponent (n+2))
  have v : ‖signCount f M - arraySum R (sample f M) diagonal‖ ≤ B*G := by
    apply cutSeries _ _ (seriesBound f m _ diagNorm) b.le
    intro z hz
    rw [norm_mul]
    apply (mul_le_of_le_one_right (norm_nonneg _) (diagNorm z)).trans
    simpa using j N h M lo hi z hz
  rw [diagMean,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos m,inv_pow,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  apply (norm_le_norm_sub_add _ _).trans
  apply (add_le_add v (i N h M lo)).trans
  have t : (2:ℝ)≤n := by exact_mod_cast hn
  have r : N^((1:ℝ)/1000) ≤ escapePower n N :=
    Real.rpow_le_rpow_of_exponent_le h (by linarith)
  have y := one_le_mul_of_one_le_of_one_le (powerUnit hn h) (one_le_pow₀ (h.trans lo) (n:=n+2))
  linarith only [le_mul_of_one_le_right (mul_pos b g).le y,
    mul_le_mul_of_nonneg_left r (by positivity : 0≤A*M^(n+2))]

theorem overlapCost (hn : 2≤n) (f : Weight (n+2)) (ψ : Profile) :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℕ, ∀ M : ℝ, 2^l≤M → M≤2*2^l → ∀ L : ℝ,
      ‖∫ t in -startTime l..startTime l, ψ (t/L)*diagMean f M‖ ≤ C*escapePower n (2^l) := by
  obtain ⟨C,c,v⟩ := diagCost hn f
  obtain ⟨D,e,w⟩ := schwartzDecay ψ 0
  refine ⟨2*D*C,by positivity,?_⟩
  intro l M lo hi L
  obtain ⟨u,r,_⟩ := earlyTimes n l
  have j : |startTime l - -startTime l|≤2 := abs_le.mpr (by constructor <;> linarith)
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=D*(C*escapePower n (2^l))) ?_).trans
  · apply (mul_le_mul_of_nonneg_left j (by unfold escapePower;positivity)).trans
    exact le_of_eq (by ring)
  · intro t _
    rw [norm_mul]
    exact mul_le_mul (by simpa using w (t/L)) (v _ (one_le_pow₀ (by norm_num)) M lo hi)
      (norm_nonneg _) e.le

#print axioms powerUnit
#print axioms diagCost
#print axioms overlapCost
end BoxCount
