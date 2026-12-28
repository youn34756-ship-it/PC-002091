import ApproximateUnit

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

open scoped FourierTransform Topology

variable {d : ℕ}

def tube (y : Ratios d) (f : Weight d) (ψ : Profile) (R : ℝ) (z : Space d) :=
  (R:ℂ)*ψ (R*(boxQ y).value z)*f z

theorem formCont (y : Ratios d) : Continuous (boxQ y).value :=
  continuous_iff_continuousAt.mpr fun v => ((boxQ y).correct v).continuousAt

theorem weightInt (f : Weight d) : Integrable f := by
  have e := (zoomInt (boxQ (fun _ => 0)) 0 f (le_refl (1:ℝ))).norm
  apply (integrable_norm_iff f.continuous.aestronglyMeasurable).mp
  simpa only [zoom,inv_one,one_smul,twistNorm] using e

theorem tubeInt (y : Ratios d) (f : Weight d) (ψ : Profile) (R : ℝ) :
    Integrable (tube y f ψ R) := by
  obtain ⟨A,_,h⟩ := schwartzDecay ψ 0
  have c : Continuous (tube y f ψ R) := (continuous_const.mul
    (ψ.continuous.comp (continuous_const.mul (formCont y)))).mul f.continuous
  apply ((weightInt f).norm.const_mul (‖(R:ℂ)‖*A)).mono' c.aestronglyMeasurable
  filter_upwards with z
  rw [tube,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by simpa using h (R*(boxQ y).value z)) (norm_nonneg _)) (norm_nonneg _)

theorem tubeIdentity (y : Ratios d) (f : Weight d) (ψ : Profile) {R : ℝ} (p : 0<R) :
    (∫ z, tube y f ψ R z) = ∫ s, 𝓕 ψ (s/R)*oscillatory y f s := by
  let G := fun s z => 𝓕 ψ (s/R)*twist (boxQ y) s f z
  have pc : Continuous phase := Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)
  have c : Continuous (Function.uncurry G) :=
    ((𝓕 ψ).continuous.comp (continuous_fst.div_const _)).mul
      ((pc.comp (continuous_fst.mul ((formCont y).comp continuous_snd))).smul
        (f.continuous.comp continuous_snd))
  have t : Integrable (Function.uncurry G) (volume.prod volume) := by
    apply ((profileIntegrable (𝓕 ψ) p).mul_prod (weightInt f)).mono c.aestronglyMeasurable
    filter_upwards with z
    simp [Function.uncurry,G,twistNorm]
  have e := integral_integral_swap (f:=G) t
  simp only [G,integral_const_mul] at e
  unfold oscillatory
  rw [e]
  apply integral_congr_ae
  filter_upwards with z
  rw [tube,←profileStretch ψ p,←integral_mul_const]
  simp only [twist,smul_eq_mul,mul_assoc]

theorem tubeLimit (h : 3≤d) {y : Ratios d} (p : ∀ i, 0<y i) (f : Weight d)
    {ψ : Profile} (e : (∫ t, ψ t)=1) :
    Tendsto (fun m => ∫ z, tube y f ψ (stretchIndex m) z) atTop (𝓝 (oscillatoryMass y f)) := by
  have j := flatLimit _ (oscillatoryMoments h p f).1 (𝓕 ψ)
  rw [transformZero,e,one_mul] at j
  simp_rw [tubeIdentity y f ψ (stretchPos _)]
  exact j

#print axioms formCont
#print axioms weightInt
#print axioms tubeInt
#print axioms tubeIdentity
#print axioms tubeLimit
end BoxCount
