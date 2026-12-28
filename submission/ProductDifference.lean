import PhysicalCount

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


theorem weightedDelta (k a : ℕ) (f : SchwartzMap E F) :
    ∃ C : ℝ, 0<C ∧ ∀ u : E, ‖u‖≤1 → ∀ x,
      ‖delta u f k x‖ * (1+‖x‖)^a ≤ C*‖u‖^k := by
  induction k generalizing F with
  | zero =>
    obtain ⟨C,c,t⟩ := weightDecay f a
    refine ⟨C,c,fun u _ x => ?_⟩
    rw [delta,pow_zero,mul_one];exact t x
  | succ k ih =>
    obtain ⟨C,c,w⟩ := ih (SchwartzMap.fderivCLM ℝ E F f)
    refine ⟨C*2^a,by positivity,?_⟩
    intro u h x
    apply (gradientStep (deltaD u f k) a (w u h) x u h).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

open scoped ComplexConjugate

def productTerm (f : SchwartzMap E ℂ) (h v : E) (m n : ℕ) (x : E) :=
  delta h f m (x+v) * conj (delta h f n x)

theorem splitProduct (f : SchwartzMap E ℂ) (h v : E) (m n : ℕ) :
    shiftDiff h (productTerm f h v m n) =
      fun x => productTerm f h v (m+1) n x + productTerm f h (v+h) m (n+1) x := by
  funext x
  simp only [shiftDiff,productTerm,delta,map_sub,add_assoc,add_comm h v]
  ring

omit [NormedSpace ℝ E] in
theorem deltaAdd (f g : E → ℂ) (h : E) (k : ℕ) (x : E) :
    delta h (fun y => f y + g y) k x = delta h f k x + delta h g k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [delta,delta,delta,ih,ih];abel

omit [NormedSpace ℝ E] in
theorem deltaShift (f : E → ℂ) (h : E) (k : ℕ) (x : E) :
    delta h f (k+1) x = delta h (shiftDiff h f) k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [delta,ih,ih,delta]

theorem productDelta (f : SchwartzMap E ℂ) (k a m n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ h : E, ‖h‖≤1 → ∀ v x : E,
      ‖delta h (productTerm f h v m n) k x‖ * (1+‖x‖)^a ≤ C*‖h‖^(k+m+n) := by
  induction k generalizing m n with
  | zero =>
    obtain ⟨A,p,w⟩ := differenceBound m f
    obtain ⟨B,q,z⟩ := weightedDelta n a f
    refine ⟨A*B,by positivity,?_⟩
    intro h r v x
    rw [delta,productTerm,norm_mul,RCLike.norm_conj,mul_assoc]
    apply (mul_le_mul (w h (x+v)) (z h r x) (by positivity) (by positivity)).trans
    rw [Nat.zero_add,pow_add]
    exact le_of_eq (by ring)
  | succ k ih =>
    obtain ⟨A,p,w⟩ := ih (m+1) n
    obtain ⟨B,q,z⟩ := ih m (n+1)
    refine ⟨A+B,by positivity,?_⟩
    intro h r v x
    rw [deltaShift,splitProduct,deltaAdd]
    apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans
    rw [add_mul,add_mul,show k+1+m+n=k+(m+1)+n by omega]
    exact add_le_add (w h r v x) (by rw [show k+(m+1)+n=k+m+(n+1) by omega];exact z h r (v+h) x)

#print axioms weightedDelta
#print axioms splitProduct
#print axioms deltaAdd
#print axioms deltaShift
#print axioms productDelta
end BoxCount
