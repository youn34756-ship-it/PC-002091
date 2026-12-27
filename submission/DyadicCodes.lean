import Avoidance

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {D k : ℕ}

def corner (k : ℕ) (x : RatioPoint D) : Fin D → ℤ := fun i => ⌊x i*(2:ℝ)^k⌋

def atCorner (k : ℕ) (p : Fin D → ℤ) : Approximation D k where
  numerator := p
  denominator := 2^k
  lower := le_rfl
  upper := by rw [pow_succ];have : 0<2^k := by positivity
              omega

theorem cornerClose (k : ℕ) (x : RatioPoint D) :
    x ∈ forbidden (atCorner k (corner k x)) := by
  intro i
  simp only [corner, atCorner, Nat.cast_pow, Nat.cast_ofNat]
  have p : (0:ℝ)<2^k := by positivity
  have a := Int.floor_le (x i*(2:ℝ)^k)
  have b := Int.lt_floor_add_one (x i*(2:ℝ)^k)
  have a' := a
  have b' := b
  rw [mul_comm (x i)] at a' b'
  rw [abs_lt]
  constructor <;> field_simp <;> linarith

def rankCode (D k H : ℕ) (tag : Fin (2^H)) (h : H≤bitBudget D k)
    (j : Fin (2^(bitBudget D k-H))) : Programs D k :=
  ⟨⟨bitBudget D k,by omega⟩,⟨tag.val*2^(bitBudget D k-H)+j.val,by
    have hi := Nat.mul_le_mul_right (2^(bitBudget D k-H)) tag.isLt
    rw [Nat.succ_mul,←pow_add,Nat.add_sub_of_le h] at hi
    dsimp only
    omega⟩⟩

def readsList (d : Decoder D) (H : ℕ) (tag : Fin (2^H))
    (L : ∀ _ : ℕ, List (Fin D → ℤ)) :=
  ∀ᶠ k in atTop, ∀ (h : H≤bitBudget D k) (j : Fin (2^(bitBudget D k-H)))
    (u : j.val < (L k).length), d k (rankCode D k H tag h j)=some (atCorner k ((L k).get ⟨j.val,u⟩))

theorem omitCorners {d : Decoder D} {H : ℕ} {tag : Fin (2^H)}
    {L : ℕ → List (Fin D → ℤ)} (reader : readsList d H tag L)
    (size : ∀ᶠ k in atTop, H≤bitBudget D k ∧ (L k).length≤2^(bitBudget D k-H))
    {x : RatioPoint D} (r : restricted d x) :
    ∀ᶠ k in atTop, corner k x ∉ L k := by
  filter_upwards [reader,size,r] with k t b u
  intro e
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp e
  let j : Fin (2^(bitBudget D k-H)) := ⟨i.val,lt_of_lt_of_le i.isLt b.2⟩
  have h : d k (rankCode D k H tag b.1 j)=some (atCorner k (corner k x)) := by
    rw [t b.1 j i.isLt]
    rw [show (L k).get ⟨j.val,i.isLt⟩=corner k x from hi]
  obtain ⟨l,hl⟩ := u _ _ h
  exact (not_le.mpr (cornerClose k x l)) hl

#print axioms cornerClose
#print axioms omitCorners
end BoxCount
