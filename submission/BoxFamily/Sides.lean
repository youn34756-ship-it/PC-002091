import BoxFamily.Normals
open BoxCount Finset Filter
noncomputable section
namespace PCBoxes
open scoped Classical
set_option maxHeartbeats 800000

variable {D : ℕ}

def rad (D s : ℕ) : ℝ := 1 / radix D ^ s

theorem radix_eq (D : ℕ) : radix D = 128 * (spanN D : ℝ) := by
  unfold radix spanN
  push_cast
  have e : width D-7+7 = width D := Nat.sub_add_cancel (by have := wide D; omega)
  calc
    _ = (2:ℝ)^(width D-7+7) := by rw [e]
    _ = _ := by rw [pow_add];ring

theorem radix_big (D : ℕ) : 128 ≤ radix D := by
  have e : 1 ≤ spanN D := Nat.one_le_pow _ _ (by decide)
  have j : (1:ℝ) ≤ spanN D := by exact_mod_cast e
  rw [radix_eq];linarith

theorem rad_pos (D s : ℕ) : 0 < rad D s := by unfold rad radix;positivity

theorem rad_step (D s : ℕ) : 128*rad D (s+1) ≤ rad D s := by
  have m : 0 < radix D := by linarith [radix_big D]
  have h : 0 < radix D ^ s := by positivity
  unfold rad
  rw [pow_succ]
  field_simp
  all_goals nlinarith [radix_big D]

def clear (D s : ℕ) (z : ℝ) : Prop :=
  ∀ (q : ℕ), 0 < q → 4*(q:ℝ)^2 ≤ radix D^s → ∀ p : ℤ,
    rad D s / 2 ≤ |z - (p:ℝ)/q|

theorem gap {s : ℕ} {p p' : ℤ} {q v : ℕ} (hq : 0<q) (hv : 0<v)
    (u : 4*(q:ℝ)^2 ≤ radix D^s) (w : 4*(v:ℝ)^2 ≤ radix D^s)
    (a : (p:ℝ)/q ≠ (p':ℝ)/v) :
    4*rad D s ≤ |(p:ℝ)/q - (p':ℝ)/v| := by
  have q0 : 0<(q:ℝ) := by exact_mod_cast hq
  have v0 : 0<(v:ℝ) := by exact_mod_cast hv
  have diff : p*(v:ℤ)-p'*(q:ℤ) ≠ 0 := by
    intro f
    apply a
    rw [div_eq_div_iff q0.ne' v0.ne']
    exact_mod_cast sub_eq_zero.mp f
  have f : (1:ℝ)≤ |(p:ℝ)*v-p'*q| := by exact_mod_cast Int.one_le_abs diff
  have g : 4*((q:ℝ)*v) ≤ radix D ^ s := by nlinarith [sq_nonneg ((q:ℝ)-v)]
  have h : 0 < radix D ^ s := by unfold radix; positivity
  rw [div_sub_div _ _ q0.ne' v0.ne',abs_div,abs_of_pos (mul_pos q0 v0)]
  unfold rad
  rw [←mul_div_assoc, div_le_div_iff₀ h (mul_pos q0 v0)]
  rw [mul_comm (q:ℝ) (p':ℝ)]
  nlinarith

theorem side (D s : ℕ) (x : ℝ) :
    clear D s (x-rad D s/2) ∨ clear D s (x+rad D s/2) := by
  by_contra bad
  unfold clear at bad
  push Not at bad
  obtain ⟨⟨q,hq,u,p,f⟩,v,hv,w,p',g⟩ := bad
  obtain ⟨a,b⟩ := abs_lt.mp f
  obtain ⟨c,d⟩ := abs_lt.mp g
  have y : (p:ℝ)/q < (p':ℝ)/v := by linarith
  have e := gap hq hv u w y.ne
  rw [abs_of_neg (sub_neg.mpr y)] at e
  linarith [rad_pos D s]

abbrev Digit (D : ℕ) := Fin D → Fin (spanN D)

def anchor (s : ℕ) (x : Ratios D) : Ratios D :=
  fun i => if clear D s (x i-rad D s/2) then x i-rad D s/2 else x i+rad D s/2

theorem chosenSide (s : ℕ) (x : Ratios D) (i : Fin D) : clear D s (anchor s x i) := by
  unfold anchor
  split
  · assumption
  · exact (side D s (x i)).resolve_left (by assumption)

def size (D s : ℕ) : ℕ := 2^(10*block D*s)
theorem size_pos (D s : ℕ) : 0 < size D s := by unfold size;positivity

theorem size_eq (D s : ℕ) : (size D s:ℝ)^(D+1) = radix D^s := by
  unfold size radix width
  push_cast
  rw [←pow_mul,←pow_mul]
  congr 1
  ring

def shift (s : ℕ) (x : Ratios D) (b : Fin D → Bool) : Ratios D :=
  fun i => x i + if b i then rad D s/8 else -(rad D s/8)

def free (s : ℕ) (x : Ratios D) (b : Fin D → Bool) :=
  ∀ q : ℕ, 0 < q → 2*(D+1)*q ≤ size D s^D → ∀ p : Fin D → ℤ,
    ∃ i, rad D s/8 ≤ |(p i:ℝ)/q-shift s x b i|

theorem hasSide (s : ℕ) (x : Ratios D) : ∃ b, free s x b := by
  by_cases h : 0<D
  · obtain ⟨m,a,⟨i,hi⟩,sm,lo,up⟩ := dirichlet h _ (size_pos D s) x
    let b : Fin D → Bool := fun j => decide (0 ≤ m j)
    refine ⟨b,?_⟩
    intro q hq cap p
    by_contra! close
    let y (j : Fin D) : ℝ := (p j:ℝ)/q
    have o (j : Fin D) :
        (0 ≤ m j ∧ 0 < y j-x j ∧ y j-x j < rad D s/4) ∨
        (m j < 0 ∧ -(rad D s/4) < y j-x j ∧ y j-x j < 0) := by
      have w : |y j-shift s x b j| < rad D s/8 := close j
      unfold shift b at w
      by_cases f : 0 ≤ m j
      · simp only [decide_eq_true f,ite_true,abs_lt] at w
        exact Or.inl ⟨f,by linarith,by linarith⟩
      · simp only [decide_eq_false f,Bool.false_eq_true,ite_false,abs_lt] at w
        exact Or.inr ⟨lt_of_not_ge f,by linarith,by linarith⟩
    have near : ∀ j, |(p j:ℝ)/q-x j| ≤ 1/(size D s:ℝ)^(D+1) := by
      intro j
      rw [size_eq]
      change |y j-x j| ≤ rad D s
      rw [abs_le]
      rcases o j with ⟨_,v,w⟩|⟨_,v,w⟩ <;> constructor <;> linarith
    have eq : form m y = a := onPlane _ (size_pos D s) x m a sm lo up q hq cap p near
    have pos : 0 < form m y - form m x := by
      unfold form
      rw [←sum_sub_distrib]
      apply sum_pos'
      · intro j _
        rw [←mul_sub]
        rcases o j with ⟨f,g,_⟩|⟨f,_,g⟩
        · exact mul_nonneg (by exact_mod_cast f) g.le
        · exact (mul_pos_of_neg_of_neg (by exact_mod_cast f) g).le
      · refine ⟨i,mem_univ _,?_⟩
        rw [←mul_sub]
        rcases o i with ⟨f,g,_⟩|⟨f,_,g⟩
        · exact mul_pos (by exact_mod_cast lt_of_le_of_ne f (Ne.symm hi)) g
        · exact mul_pos_of_neg_of_neg (by exact_mod_cast f) g
    linarith
  · refine ⟨fun _ => false,?_⟩
    intro q hq cap
    have e : D=0 := by omega
    rw [e,pow_zero] at cap
    omega

def faces (s : ℕ) (x : Ratios D) := (univ : Finset (Fin D → Bool)).filter (free s x)

theorem facesExist (s : ℕ) (x : Ratios D) : (faces s x).Nonempty := by
  obtain ⟨v,h⟩ := hasSide s x
  exact ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩⟩

@[instance_reducible] def sideOrder (D : ℕ) : LinearOrder (Fin D → Bool) :=
  LinearOrder.lift' List.ofFn List.ofFn_injective

def face (s : ℕ) (x : Ratios D) :=
  let _ := sideOrder D
  (faces s x).min' (facesExist s x)

theorem faceFree (s : ℕ) (x : Ratios D) : free s x (face s x) := by
  let _ := sideOrder D
  have y : face s x ∈ faces s x := min'_mem _ _
  exact (mem_filter.mp y).2

def target (s : ℕ) (x : Ratios D) := shift s (anchor s x) (face s (anchor s x))

#print axioms radix_eq
#print axioms radix_big
#print axioms rad_pos
#print axioms rad_step
#print axioms gap
#print axioms side
#print axioms chosenSide
#print axioms size_pos
#print axioms size_eq
#print axioms hasSide
#print axioms facesExist
#print axioms faceFree
end PCBoxes
