import WeightedSeries
import PolyBounds

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def liftHeight (N δ s : ℝ) : ℂ := heightTest N (1+δ) s

def standardTest (N δ : ℝ) (f : ℝ → ℂ) :=
  f=liftHeight N δ ∨ ∃ a b : ℤ, f=trigTest N (radius N δ) a b

def profile (N δ C : ℝ) (f : ℝ → ℂ) :=
  Continuous f ∧ Function.Periodic f 1 ∧
  (∀ x, ‖f x‖ ≤ 25*N^2) ∧
  (∀ x y, ‖f x-f y‖ ≤ (2+200*Real.pi)*N^4*|x-y|) ∧
  (∫ x in (0:ℝ)..1, ‖f x‖^2) ≤ C*(N^δ)^3

theorem testProfile {δ : ℝ} (hp : 0<δ) (hd : δ≤1/4) :
    ∃ C : ℝ, 1≤C ∧ ∀ N : ℝ, 1≤N → ∀ f, standardTest N δ f → profile N δ C f := by
  obtain ⟨C,c,t⟩ := trigBounds hp hd
  obtain ⟨B,b,w⟩ := secondMoment hp
  refine ⟨C+B,by linarith,?_⟩
  intro N hn f h
  have u : 0<N := by linarith
  rcases h with rfl|⟨a,v,rfl⟩
  · have p : 1≤1+δ := by linarith
    have q : 1+δ≤2 := by linarith
    obtain ⟨j,k,r⟩ := heightBasic hn p q
    have g (x : ℝ) : ‖liftHeight N δ x‖=heightTest N (1+δ) x := by
      rw [liftHeight,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (r x).1]
    refine ⟨Complex.continuous_ofReal.comp j,fun x => congrArg Complex.ofReal (k x),?_,?_,?_⟩
    · intro x;rw [g];nlinarith [(r x).2]
    · intro x y
      rw [liftHeight,liftHeight,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      apply (heightLip hn p q x y).trans
      gcongr;linarith [Real.pi_pos]
    · simp_rw [g]
      apply (w N hn).trans
      rw [mul_comm (2:ℝ) δ,Real.rpow_mul u.le,Real.rpow_two]
      exact mul_le_mul (by linarith) (pow_le_pow_right₀ (Real.one_le_rpow hn hp.le)
        (by decide : 2≤3)) (sq_nonneg _) (by linarith)
  · obtain ⟨z,_,i,l,j,k⟩ := t N hn a v
    refine ⟨k,j,i,fun x y => (l x y).trans ?_,z.trans ?_⟩
    · gcongr;linarith
    · gcongr;linarith

theorem profileReverse {N δ C : ℝ} {f : ℝ → ℂ} (h : profile N δ C f) :
    profile N δ C (fun x => f (-x)) := by
  obtain ⟨c,p,b,l,w⟩ := h
  refine ⟨c.comp continuous_neg,?_,fun x => b _,?_,?_⟩
  · intro x
    have t := p (-(x+1))
    rw [show -(x+1)+1= -x by ring] at t
    exact t.symm
  · intro x y
    simpa only [neg_sub_neg,abs_sub_comm y x] using l (-x) (-y)
  · have k : Function.Periodic (fun t => ‖f t‖^2) 1 := fun t => by simp only [p t]
    rw [intervalIntegral.integral_comp_neg (fun t => ‖f t‖^2)]
    have e := k.intervalIntegral_add_eq (-1) 0
    norm_num at e ⊢
    exact e.trans_le w

#print axioms testProfile
#print axioms profileReverse
end BoxCount
