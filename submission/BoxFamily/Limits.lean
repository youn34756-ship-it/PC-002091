import BoxFamily.NextStep
open BoxCount Finset Filter
noncomputable section
namespace PCBoxes
set_option maxHeartbeats 800000
attribute [local irreducible] active points spanN width child
open scoped Classical
variable {n : ℕ}

variable {D : ℕ}

def path (X : ℕ → Ratios D) :=
  X 0 = (fun _ => 2) ∧ ∀ s, ∃ a, X (s+1) = child s (X s) a

variable {X : ℕ → Ratios D}

def lower (X : ℕ → Ratios D) (i : Fin D) (s : ℕ) := X s i - rad D s
def upper (X : ℕ → Ratios D) (i : Fin D) (s : ℕ) := X s i + rad D s
def value (X : ℕ → Ratios D) : Ratios D := fun i => sSup (Set.range (lower X i))

theorem nesting (p : path X) (i : Fin D) :
    Monotone (lower X i) ∧ Antitone (upper X i) := by
  have f (s : ℕ) : |X (s+1) i-X s i| ≤ 3*rad D s/4 := by
    obtain ⟨a,u⟩ := p.2 s
    rw [u]
    exact displacement s (X s) a i
  constructor
  · apply monotone_nat_of_le_succ
    intro s
    unfold lower
    linarith [(abs_le.mp (f s)).1,rad_step D s,rad_pos D (s+1)]
  · apply antitone_nat_of_succ_le
    intro s
    unfold upper
    linarith [(abs_le.mp (f s)).2,rad_step D s,rad_pos D (s+1)]

theorem encloses (p : path X) (i : Fin D) (s : ℕ) :
    |value X i-X s i| ≤ rad D s := by
  obtain ⟨l,u⟩ := nesting p i
  have bound : ∀ z ∈ Set.range (lower X i), z ≤ upper X i s := by
    rintro _ ⟨t,rfl⟩
    rcases le_total t s with e | e
    · exact (l e).trans (by unfold lower upper;linarith [rad_pos D s])
    · exact le_trans (by unfold lower upper;linarith [rad_pos D t]) (u e)
  have a : lower X i s ≤ value X i :=
    le_csSup (show BddAbove (Set.range (lower X i)) from ⟨_,bound⟩) (Set.mem_range_self s)
  have b : value X i ≤ upper X i s := csSup_le (Set.range_nonempty _) bound
  unfold lower at a
  unfold upper at b
  rw [abs_le]
  constructor <;> linarith

theorem positive (p : path X) (i : Fin D) : 0 < value X i := by
  have e := encloses p i 0
  rw [p.1] at e
  simp only [rad,pow_zero,div_one] at e
  linarith [(abs_le.mp e).1]

theorem badly (p : path X) (i : Fin D) (q : ℕ) (hq : 0 < q) (a : ℤ) :
    1 / (16 * radix D * (q:ℝ)^2) ≤ |value X i - (a:ℝ)/q| := by
  have q1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have r := radix_big D
  obtain ⟨s,lo,hi⟩ := exists_nat_pow_near (by nlinarith : 1 ≤ 4*(q:ℝ)^2)
    (by linarith : (1:ℝ)<radix D)
  obtain ⟨j,u⟩ := p.2 (s+1)
  have e := encloses p i (s+1+1)
  rw [u] at e
  have safe := chosenSide (s+1) (X (s+1)) i q hq hi.le a
  have ne := pad (s+1) (X (s+1)) j i
  let z := anchor (s+1) (X (s+1)) i
  have m : |value X i - z| ≤ rad D (s+1)/4 := by
    apply (abs_sub_le _ (child (s+1) (X (s+1)) j i) _).trans
    unfold z
    linarith [rad_step D (s+1),rad_pos D (s+1+1)]
  rw [abs_sub_comm] at m
  have f : 1/(16*radix D*(q:ℝ)^2) ≤ rad D (s+1)/4 := by
    have l : 0<radix D := by linarith
    have k : 0<(q:ℝ) := by linarith
    unfold rad
    rw [pow_succ]
    field_simp
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right lo l.le]
  have t := abs_sub_le z (value X i) ((a:ℝ)/q)
  unfold z at t m
  linarith

theorem good_ratios {Y : ℕ → Ratios (n+1)} (p : path Y)
    (g : ∀ s, score s (Y s) < 1) : arithmeticCondition (value Y) := by
  intro A
  let b := width (n+1)
  have hb : 0 < b := by have : 10 ≤ b := wide _;omega
  filter_upwards [eventually_ge_atTop (b*max (horizon (n+1)) A)] with k hk
  let t := k/b
  have v : max (horizon (n+1)) A ≤ t := (Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm];exact hk)
  have u := (max_le_iff.mp v)
  intro z hz
  have m : center k z ∈ points n t := by
    unfold points
    apply mem_biUnion.mpr
    refine ⟨k%b,mem_range.mpr (Nat.mod_lt k hb),mem_biUnion.mpr ⟨A,mem_range.mpr (by omega),?_⟩⟩
    have j : width (n+1)*t + k % b = k := by
      rw [add_comm];exact Nat.mod_add_div k b
    rw [j]
    exact mem_image.mpr ⟨z,List.mem_toFinset.mpr hz,rfl⟩
  by_contra! f
  apply exclusion t (Y t) (g t) u.1 _ m
  intro i
  have h : |value Y i-center k z i| < 1/(2:ℝ)^k :=
    lt_of_not_ge (fun e => (not_le.mpr (f i)) ((cornerDistance k (z i) (value Y i)).mp e))
  have d : 1/(2:ℝ)^k ≤ rad (n+1) t := by
    unfold rad radix
    rw [←pow_mul]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le k b))
  have a := encloses p i t
  rw [abs_sub_comm] at a
  linarith [abs_sub_le (Y t i) (value Y i) (center k z i)]

#print axioms nesting
#print axioms encloses
#print axioms positive
#print axioms badly
#print axioms good_ratios
end PCBoxes
