import SignAsymptotic

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n d l : ℕ} {x : Ratios (n+1)} {M N T L : ℝ}

open scoped FourierTransform


theorem oscillatoryCont (y : Ratios d) (f : Weight d) :
    Continuous (oscillatory y f) := by
  have w : Integrable (fun z => ‖f z‖) := by
    have e := (zoomInt (boxQ y) 0 f (le_refl (1:ℝ))).norm
    simpa only [zoom,inv_one,one_smul,twistNorm] using e
  apply continuous_of_dominated (F:=fun s => twist (boxQ y) s f) _ _ w
  · filter_upwards with z
    have e : Continuous (fun s : ℝ => phase (s*(boxQ y).value z)) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
    exact e.smul continuous_const
  · intro s
    exact (continuous_iff_continuousAt.mpr
      fun z => (twistD (boxQ y) s f z).continuousAt).aestronglyMeasurable
  · exact fun s => Eventually.of_forall fun z => (twistNorm _ _ _ _).le

def truncatedVolume (y : Ratios d) (f : Weight d) (ψ : Profile) (M L a : ℝ) :=
  ∫ s in -(M^2*a)..M^2*a, ψ (s/(M^2*L))*oscillatory y f s

theorem volumeScale (y : Ratios (n+2)) (f : Weight (n+2)) (ψ : Profile)
    (p : 0<M) (q : 0<L) (a : ℝ) :
    (∫ t in -a..a, ψ (t/L)*((M:ℂ)^(n+2)*oscillatory y f (M^2*t))) =
      (M:ℂ)^n*truncatedVolume y f ψ M L a := by
  unfold truncatedVolume
  rw [←mul_neg,←intervalIntegral.smul_integral_comp_mul_left
    (fun s => ψ (s/(M^2*L))*oscillatory y f s),Complex.real_smul,Complex.ofReal_pow,
    ←mul_assoc,←pow_add,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [show M^2*t/(M^2*L)=t/L by field_simp,mul_left_comm]

theorem centerEstimate (y : Ratios (n+2)) (f : Weight (n+2)) (ψ : Profile) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℝ, 1≤M → ∀ L : ℝ, 0<L → ∀ a : ℝ, 0≤a → a≤lowerCut M →
      ‖center y f ψ M L a - (M:ℂ)^n*truncatedVolume y f ψ M L a‖ ≤ C := by
  obtain ⟨A,p,v⟩ := centralTheta y f 0
  obtain ⟨B,q,w⟩ := schwartzDecay ψ 0
  refine ⟨B*A*2,by positivity,?_⟩
  intro M h L r a u t
  have m : 0<M := by linarith
  have c : Continuous (fun t : ℝ => ψ (t/L)) := ψ.continuous.comp (continuous_id.div_const _)
  have j : Continuous (fun t : ℝ => (M:ℂ)^(n+2)*oscillatory y f (M^2*t)) :=
    continuous_const.mul ((oscillatoryCont y f).comp (continuous_const.mul continuous_id))
  rw [center,←volumeScale y f ψ m r,←intervalIntegral.integral_sub
    (f:=fun t => ψ (t/L)*theta y f M false t)
    (g:=fun t => ψ (t/L)*((M:ℂ)^(n+2)*oscillatory y f (M^2*t)))
    ((c.mul (thetaCont _ _ m _)).intervalIntegrable _ _) ((c.mul j).intervalIntegrable _ _)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=B*A) ?_).trans
  · have l : lowerCut M≤1 := Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;> linarith)) (by positivity)
  · intro z hz
    rw [Set.uIoc_of_le (by linarith : -a≤a)] at hz
    have e := (abs_le.mpr ⟨hz.1.le,hz.2⟩).trans t
    simp only [←mul_sub,norm_mul]
    exact mul_le_mul (by simpa using w (z/L)) (by simpa using v M h z e) (norm_nonneg _) q.le

#print axioms oscillatoryCont
#print axioms volumeScale
#print axioms centerEstimate
end BoxCount
