import TestClass

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def testFunction (N δ : ℝ) (f : ℝ → ℂ) :=
  standardTest N δ f ∨ ∃ g, standardTest N δ g ∧ f=fun s => g (-s)

theorem profileSeries {N δ C : ℝ} (hn : 1≤N) {f : ℝ → ℂ} (h : profile N δ C f) :
    Summable (weightedTerm f) ∧
    (∑' n : ℤ, weightedTerm f n)^2 ≤
      40*(∫ x in (0:ℝ)..1, ‖f x‖^2)*(1+Real.log N)+2*(2+200*Real.pi)^2 :=
  weightedFull h.2.1 h.1 hn (by positivity) h.2.2.2.1
    (MemLp.of_bound h.1.aestronglyMeasurable _ (ae_of_all _ h.2.2.1))

theorem periodicEstimates {δ : ℝ} (hp : 0<δ) (hd : δ≤1/4) :
    ∃ C : ℝ, 1≤C ∧ ∀ N : ℝ, 1≤N → ∀ f, testFunction N δ f →
    profile N δ C f ∧ Summable (weightedTerm f) ∧
    (∑' n : ℤ, weightedTerm f n)^2 ≤ C*(N^δ)^3*(1+Real.log N) := by
  obtain ⟨B,u,k⟩ := testProfile hp hd
  let L := 2*(2+200*Real.pi)^2
  have l : 0≤L := by unfold L;positivity
  refine ⟨40*B+L,by linarith,?_⟩
  intro N hn f hf
  have b : profile N δ B f := by
    rcases hf with g|⟨a,g,rfl⟩
    · exact k N hn f g
    · exact profileReverse (k N hn a g)
  have a := Real.one_le_rpow hn hp.le
  have t : 1≤(N^δ)^3 := one_le_pow₀ a
  have y := Real.log_nonneg hn
  have z : 1≤1+Real.log N := by linarith
  have e := b.2.2.2.2
  obtain ⟨s,r⟩ := profileSeries hn b
  refine ⟨⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1,e.trans ?_⟩,s,r.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · rw [add_mul (40*B) L,add_mul (40*B*_) (L*_ ),mul_assoc 40 B]
    apply add_le_add
    · gcongr
    · exact le_trans (le_mul_of_one_le_right l t)
        (le_mul_of_one_le_right (mul_nonneg l (by linarith)) z)

#print axioms profileSeries
#print axioms periodicEstimates
end BoxCount
