import SignPartition

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d : ℕ} {M : ℝ}


def embedZero (i : Fin (d+1)) (u : Points d) : Points (d+1) :=
  i.insertNth (α:=fun _ => ℤ) 0 u

theorem injectZero (i : Fin (d+1)) : Function.Injective (embedZero i) := by
  intro u v h
  have e := congrArg (i.removeNth (α:=fun _ => ℤ)) h
  simpa [embedZero] using e

def slice (f : Weight d) (M : ℝ) (σ : Sign d) (i : Fin d) (u : Points d) :=
  if u i=0 then ‖signValue f M σ u‖ else 0

theorem sliceSum (i : Fin (d+1)) (f : Weight (d+1)) (σ : Sign (d+1)) (M : ℝ) :
    (∑' u, slice f M σ i u) = ∑' v, ‖signValue f M σ (embedZero i v)‖ := by
  have e : Function.support (slice f M σ i) ⊆ Set.range (embedZero i) := by
    intro u hu
    have a : u i=0 := by
      by_contra t
      exact hu (by simp [slice,t])
    refine ⟨i.removeNth (α:=fun _ => ℤ) u,?_⟩
    rw [embedZero,Fin.insertNth_removeNth,←a,Function.update_eq_self]
  rw [←(injectZero i).tsum_eq e]
  apply tsum_congr
  intro v
  simp [slice,embedZero]

theorem tagError (f : Weight d) (M : ℝ) (σ : Sign d) (u : Points d) :
    ‖tagged f M σ u - signValue f M σ u‖ ≤ ∑ i, slice f M σ i u := by
  have p (i : Fin d) (_ : i∈univ) : 0≤slice f M σ i u := by
    unfold slice;split <;> simp
  unfold tagged
  split
  · rw [sub_self,norm_zero];exact sum_nonneg p
  · next v =>
    have w : ∃ i, u i=0 := by
      by_contra! a
      apply v
      funext i
      have e := a i
      unfold tagSite signSite
      cases σ i
      · simp;omega
      · simp
    obtain ⟨i,e⟩ := w
    simpa [slice,e] using single_le_sum p (mem_univ i)

theorem totalTagError (f : Weight d) (h : 0<M) (σ : Sign d) :
    ‖(∑' u, tagged f M σ u) - (∑' u, signValue f M σ u)‖ ≤
      ∑ i, ∑' u, slice f M σ i u := by
  have e : Summable (fun u => ‖signValue f M σ u‖) :=
    (sampleSummable f h).comp_injective (injectSite σ)
  have j : Summable (tagged f M σ) := by
    apply Summable.of_norm_bounded e
    intro u
    unfold tagged
    split <;> simp
  have w (i : Fin d) (_ : i∈univ) : Summable (slice f M σ i) := by
    apply Summable.of_nonneg_of_le _ _ e <;> intro u <;> unfold slice <;> split <;> simp
  rw [←j.tsum_sub e.of_norm,←Summable.tsum_finsetSum w]
  exact (norm_tsum_le_tsum_norm (j.sub e.of_norm).norm).trans
    ((j.sub e.of_norm).norm.tsum_le_tsum (tagError f M σ) (summable_sum w))

#print axioms injectZero
#print axioms sliceSum
#print axioms tagError
#print axioms totalTagError
end BoxCount
