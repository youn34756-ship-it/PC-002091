import CoefficientDecay

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem rootDifference {j : ℕ} (h : 1≤j) :
    (1:ℝ)/(4*(j+1))*(Real.sqrt (j+1))⁻¹ ≤
      (1/2)*((Real.sqrt j)⁻¹-(Real.sqrt (j+1))⁻¹) := by
  have h0 : (0:ℝ)<j := by exact_mod_cast h
  let a := Real.sqrt ((j:ℝ)+1)
  let b := Real.sqrt (j:ℝ)
  have ap : 0<a := by unfold a;positivity
  have bp : 0<b := by unfold b;positivity
  have p : a^2=(j:ℝ)+1 := Real.sq_sqrt (by positivity)
  have q : b^2=(j:ℝ) := Real.sq_sqrt (by positivity)
  have k : b≤a := Real.sqrt_le_sqrt (by linarith)
  have eq : (a+b)*(a-b)=1 := by nlinarith
  have e : b*(a+b) ≤ 2*((j:ℝ)+1) := by nlinarith
  have f := mul_le_mul_of_nonneg_right e (sub_nonneg.mpr k)
  rw [mul_assoc b,eq,mul_one] at f
  change 1/(4*((j:ℝ)+1))*a⁻¹≤1/2*(b⁻¹-a⁻¹)
  field_simp
  linarith

def weightedTerm (f : ℝ → ℂ) (n : ℤ) := ‖coefficient f n‖*rootWeight n

theorem term_pos (f : ℝ → ℂ) (n : ℤ) : 0 ≤ weightedTerm f n := by
  unfold weightedTerm rootWeight;positivity

theorem pointTail {f : ℝ → ℂ} (p : Function.Periodic f 1) (c : Continuous f)
    {A : ℝ} (ha : 0≤A) (lip : ∀ s t, ‖f s-f t‖≤A*|s-t|)
    {j : ℕ} (h : 1≤j) (n : ℤ) (v : n.natAbs=j+1) :
    weightedTerm f n ≤ A/2*((Real.sqrt j)⁻¹-(Real.sqrt (j+1))⁻¹) := by
  unfold weightedTerm rootWeight
  have u := coeffDecay p c lip (n:=n) (by omega)
  apply (mul_le_mul_of_nonneg_right u (by positivity : 0≤(Real.sqrt (n.natAbs:ℝ))⁻¹)).trans
  rw [v,Nat.cast_add,Nat.cast_one]
  convert mul_le_mul_of_nonneg_left (rootDifference h) ha using 1 <;> ring

theorem window_add (j : ℕ) (g : ℤ → ℝ) :
    ∑ n ∈ window (j+1), g n =
      g (-(j:ℤ)-1)+g ((j:ℤ)+1)+∑ n ∈ window j, g n := by
  have eq : window (j+1) = insert (-(j:ℤ)-1) (insert ((j:ℤ)+1) (window j)) := by
    ext i;simp only [window,mem_insert,mem_Icc];omega
  rw [eq,sum_insert (by simp [window];omega),sum_insert (by simp [window]),add_assoc]

theorem sumTail {f : ℝ → ℂ} (p : Function.Periodic f 1) (c : Continuous f)
    {A : ℝ} (ha : 0≤A) (lip : ∀ s t, ‖f s-f t‖≤A*|s-t|)
    {K : ℕ} (h : 1≤K) (L : ℕ) (b : K≤L) :
    (∑ n ∈ window L, weightedTerm f n) + A*(Real.sqrt L)⁻¹ ≤
    (∑ n ∈ window K, weightedTerm f n) + A*(Real.sqrt K)⁻¹ := by
  induction L, b using Nat.le_induction with
  | base => exact le_rfl
  | succ j u ih =>
    have a := pointTail p c ha lip (h.trans u) (-(j:ℤ)-1) (by omega)
    have d := pointTail p c ha lip (h.trans u) ((j:ℤ)+1) (by omega)
    rw [window_add,Nat.cast_add,Nat.cast_one]
    linarith

#print axioms rootDifference
#print axioms term_pos
#print axioms pointTail
#print axioms window_add
#print axioms sumTail
end BoxCount
