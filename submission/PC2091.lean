import CriticalConstant

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

open Asymptotics
variable {n : ℕ} {x : Ratios (n+1)} {b : ℝ}

def boxResult (x : Ratios (n+1)) (b : ℝ) : Prop :=
  let y : Ratios (n+2) := Fin.cons b x
  escapeClaim x b ∧ (∀ M : ℝ, 0<M → ∀ ξ : ℝ, ∀ i, minimumSpec (y i) M ξ) ∧
  surfaceCertificate y ∧
  ∀ f : Weight (n+2), Integrable (coneIntegrand y f) (coneSurface y) ∧
  (∀ σ : Sign (n+2), Integrable (fun u => f (graphMap σ u))) ∧
  ∀ ψ : Profile, (∀ M : ℝ, 0<M → ∀ L : ℝ, Summable (fun z => sample f M z*ψ (L*linearForm y z))) ∧
  powerLaw y f ψ ∧ criticalError y f ψ =o[atTop] (fun M : ℝ => M^(n+2))

theorem pc2091 (hn : 2≤n) (hx : ∀ i, 0<x i) (hb : 0<b)
    (g : arithmeticCondition (ratios x b)) : boxResult x b := by
  have p : ∀ i, 0<(Fin.cons b x : Ratios (n+2)) i := by
    intro i
    cases i using Fin.cases with
    | zero => simpa using hb
    | succ i => simpa using hx i
  refine ⟨rectangularEscape hn hx hb g,fun M m ξ i => rowMinimum (p i) m ξ,coneGeometry p,?_⟩
  intro f
  obtain ⟨a,e⟩ := densityIdentity (by omega) p f
  refine ⟨a,signsInt f,?_⟩
  intro ψ
  have t : quantitative (Fin.cons b x) f ψ (oscillatoryMass (Fin.cons b x) f) :=
    infiniteExpansion hn hx hb g f ψ
  rw [e] at t
  exact ⟨fun _ m L => countSummable _ _ _ m L,exactPower t,criticalLittle t⟩

theorem pc2091AlmostEverywhere (hn : 2≤n) :
    ∀ᵐ r : Ratios (n+1), (∀ i, 0<r i) → ∀ b : ℝ, 0<b → boxResult (fun i => r i*b) b := by
  filter_upwards [arithmeticFull n] with r t
  intro p b hb
  apply pc2091 hn (fun i => mul_pos (p i) hb) hb
  rw [show ratios (fun i => r i*b) b = r by funext i;rw [ratios,mul_div_cancel_right₀ _ hb.ne']]
  exact t

#print axioms pc2091
#print axioms pc2091AlmostEverywhere
end BoxCount
