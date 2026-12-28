import SliceBound

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d : ℕ} {M : ℝ}


def graphMap (σ : Sign d) : Plane d →L[ℝ] Space d :=
  ContinuousLinearMap.pi fun i =>
    let p : Plane d →L[ℝ] ℝ := ContinuousLinearMap.proj i
    p.prod (if σ i then p else -p)

theorem graphApply (σ : Sign d) (u : Plane d) (i : Fin d) :
    graphMap σ u i = (u i,if σ i then u i else -u i) := by
  cases h : σ i <;> simp [graphMap,h]

theorem graphDominates (σ : Sign d) (x : Plane d) :
    ‖x‖≤‖graphMap σ x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  apply le_trans _ (norm_le_pi_norm _ i)
  rw [graphApply,Prod.norm_def]
  exact le_max_left _ _

def graphWeight (σ : Sign d) (f : Weight d) : SchwartzMap (Plane d) ℂ :=
  SchwartzMap.compCLM ℂ (graphMap σ).hasTemperateGrowth
    ⟨1,1,fun x => by rw [pow_one,one_mul];linarith [graphDominates σ x]⟩ f

theorem graphSite (σ : Sign d) (u : Points d) :
    graphMap σ (liftPoint u) = liftSite (signSite σ u) := by
  funext i
  rw [graphApply]
  cases h : σ i <;> simp [liftPoint,liftSite,signSite,h]

def zeroPhase (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : QuadraticPhase E where
  value := fun _ => 0
  diff := 0
  correct := fun _ => hasFDerivAt_const _ _

theorem graphQuadrature (f : Weight (d+1)) (σ : Sign (d+1)) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℝ, 1≤M →
      ‖(∑' u, signValue f M σ u) - (M:ℂ)^(d+1) *
        (∫ x, f (graphMap σ x))‖ ≤ C*M^d := by
  obtain ⟨C,c,v⟩ := quadrature (piTiles scalarTiles (d+1))
    (zeroPhase _) (graphWeight σ f) 0
  refine ⟨C,c,?_⟩
  intro M h
  have p : 0<M := by linarith
  have e := v M h 0
  have w : twist (zeroPhase _) 0 (graphWeight σ f) =
      (fun x => f (graphMap σ x)) := by
    funext x
    rw [twist,zero_mul,phase_zero,one_smul];rfl
  have j : discrete (piTiles scalarTiles (d+1)) (zoom M (fun x => f (graphMap σ x))) =
      ∑' u, signValue f M σ u := by
    apply tsum_congr
    intro u
    change f (graphMap σ (M⁻¹ • liftPoint u)) = _
    rw [map_smul,graphSite]
    rfl
  rw [w,j,Module.finrank_pi,Fintype.card_fin] at e
  simp only [rate,Complex.ofReal_zero,mul_zero,norm_zero,add_zero,one_mul,Nat.zero_add,pow_one] at e
  apply e.trans
  rw [pow_succ M d,mul_assoc C, mul_assoc, mul_inv_cancel₀ p.ne',mul_one]

#print axioms graphApply
#print axioms graphDominates
#print axioms graphSite
#print axioms graphQuadrature
end BoxCount
