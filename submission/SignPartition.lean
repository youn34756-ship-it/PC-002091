import CentralTheta

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d : ℕ} {M : ℝ}


abbrev Sign (d : ℕ) := Fin d → Bool
abbrev Points (d : ℕ) := Fin d → ℤ
abbrev Plane (d : ℕ) := Fin d → ℝ

def signSite (σ : Sign d) (u : Points d) : Site d :=
  fun i => (u i, if σ i then u i else -u i)

def tagSite (z : Site d) : Sign d := fun i => decide ((z i).1=(z i).2)

theorem injectSite (σ : Sign d) : Function.Injective (signSite σ) := by
  intro x y h
  exact funext fun i => congrArg Prod.fst (congrFun h i)

theorem realizeTag {z : Site d} (p : ∀ i, frequency (z i)=0) :
    signSite (tagSite z) (fun i => (z i).1) = z := by
  funext i
  refine Prod.ext rfl ?_
  simp only [signSite,tagSite,decide_eq_true_eq]
  split
  · assumption
  · next w =>
    have a := (zeroFrequency.mp (p i)).resolve_left w
    omega

theorem signDiagonal (σ : Sign d) (u : Points d) : diagonal (signSite σ u)=1 := by
  apply ite_eq_left
  intro i
  rw [frequency,zeroFrequency]
  simp only [signSite]
  split <;> simp

def signValue (f : Weight d) (M : ℝ) (σ : Sign d) (u : Points d) :=
  sample f M (signSite σ u)

def tagged (f : Weight d) (M : ℝ) (σ : Sign d) (u : Points d) :=
  if tagSite (signSite σ u)=σ then signValue f M σ u else 0

theorem signPartition (f : Weight d) (h : 0<M) :
    signCount f M = ∑ σ : Sign d, ∑' u, tagged f M σ u := by
  let H := fun σ (z : Site d) => if tagSite z=σ then sample f M z * diagonal z else 0
  have i (σ : Sign d) : Summable (H σ) := by
    apply Summable.of_norm_bounded (sampleSummable f h)
    intro z
    unfold H
    split
    · rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (diagNorm z)
    · simp
  have j (z : Site d) : sample f M z*diagonal z = ∑ σ, H σ z := by simp [H]
  unfold signCount
  simp_rw [j]
  rw [Summable.tsum_finsetSum (fun σ _ => i σ)]
  apply sum_congr rfl
  intro σ _
  have t : Function.support (H σ) ⊆ Set.range (signSite σ) := by
    intro z hz
    change H σ z≠0 at hz
    have e : tagSite z=σ := by by_contra u;simp [H,u] at hz
    have w : ∀ i, frequency (z i)=0 := by by_contra u;simp [H,diagonal,u] at hz
    exact ⟨_, e ▸ realizeTag w⟩
  rw [←(injectSite σ).tsum_eq t]
  apply tsum_congr
  intro u
  simp [H,signDiagonal,tagged,signValue]

#print axioms injectSite
#print axioms realizeTag
#print axioms signDiagonal
#print axioms signPartition
end BoxCount
