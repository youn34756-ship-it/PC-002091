import BoxFamily.Budget
open BoxCount Finset Filter
noncomputable section
namespace PCBoxes
set_option maxHeartbeats 800000

variable {D : ℕ}
def form (m : Fin D → ℤ) (x : Ratios D) : ℝ := ∑ i, (m i:ℝ)*x i

theorem dirichlet (hD : 0<D) (K : ℕ) (hk : 0<K) (x : Ratios D) :
    ∃ (m : Fin D → ℤ) (a : ℤ), (∃ i, m i ≠ 0) ∧ (∀ i, |(m i:ℝ)| ≤ K) ∧
      0 ≤ form m x - a ∧ form m x - a ≤ 1 / (K:ℝ)^D := by
  let V := Fin D → Fin (K+1)
  let N := K^D
  have pos : 0 < (N:ℝ) := by unfold N; positivity
  let f (v : V) := ∑ i, ((v i).val:ℝ)*x i
  let g (v : V) := Int.fract (f v)*N
  have non (v : V) : 0 ≤ g v := mul_nonneg (Int.fract_nonneg _) pos.le
  let bin (v : V) : Fin N := ⟨⌊g v⌋₊,(Nat.floor_lt (non v)).mpr
      (mul_lt_of_lt_one_left pos (Int.fract_lt_one _))⟩
  have c : Fintype.card (Fin N) < Fintype.card V := by
    simp only [V,N,Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) hD.ne'
  obtain ⟨u,v,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt bin c
  have pair : ∃ u v : V, u ≠ v ∧ bin u = bin v ∧ g v ≤ g u := by
    rcases le_total (g u) (g v) with h|h
    · exact ⟨v,u,ne.symm,same.symm,h⟩
    · exact ⟨u,v,ne,same,h⟩
  obtain ⟨l,r,lr,b,e⟩ := pair
  let m (i : Fin D) : ℤ := (l i).val - (r i).val
  let a := ⌊f l⌋ - ⌊f r⌋
  have eq : (form m x - a)*N = g l-g r := by
    have t : form m x = f l-f r := by
      unfold form f m
      rw [←sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      push_cast
      ring
    rw [t]
    unfold g Int.fract a
    push_cast
    ring
  have upper : g l - g r ≤ 1 := by
    have w : ⌊g l⌋₊ = ⌊g r⌋₊ := congrArg Fin.val b
    have j := Nat.lt_floor_add_one (g l)
    rw [w] at j
    linarith [Nat.floor_le (non r)]
  refine ⟨m,a,?_,?_,?_,?_⟩
  · by_contra! h
    apply lr
    funext i
    apply Fin.ext
    have j := h i
    unfold m at j
    omega
  · intro i
    unfold m
    have z : |((l i).val:ℤ)-(r i).val| ≤ K := by
      rw [abs_le];constructor <;> omega
    exact_mod_cast z
  · exact nonneg_of_mul_nonneg_left (by rw [eq];linarith) pos
  · have z := (le_div_iff₀ pos).mpr (eq.trans_le upper)
    simpa only [N,Nat.cast_pow] using z

theorem onPlane (K : ℕ) (hk : 0<K) (x : Ratios D) (m : Fin D → ℤ) (a : ℤ)
    (small : ∀ i, |(m i:ℝ)| ≤ K) (lo : 0 ≤ form m x-a) (hi : form m x-a ≤ 1/(K:ℝ)^D)
    (q : ℕ) (hq : 0<q) (cap : 2*(D+1)*q ≤ K^D) (p : Fin D → ℤ)
    (near : ∀ i, |(p i:ℝ)/q-x i| ≤ 1/(K:ℝ)^(D+1)) :
    form m (fun i => (p i:ℝ)/q) = a := by
  have qr : 0 < (q:ℝ) := by exact_mod_cast hq
  have kr : 0 < (K:ℝ) := by exact_mod_cast hk
  let y (i : Fin D) := (p i:ℝ)/q
  have dev : |form m y - form m x| ≤ D*(1/(K:ℝ)^D) := by
    unfold form
    rw [←sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (sum_le_card_nsmul _ _ (1/(K:ℝ)^D) ?_)
    · simp
    intro i _
    rw [←mul_sub,abs_mul]
    apply le_trans (mul_le_mul (small i) (near i) (abs_nonneg _) kr.le)
    rw [pow_succ]
    field_simp
    simp
  have e : |form m y-a| < 1/q := by
    have c : (2:ℝ)*(D+1)*q ≤ (K:ℝ)^D := by exact_mod_cast cap
    have v : ((D:ℝ)+1)/(K:ℝ)^D < 1/q := by
      rw [div_lt_div_iff₀ (by positivity) qr]
      nlinarith [show 0 ≤ (D:ℝ) by positivity]
    rw [add_div] at v
    rw [abs_lt]
    rw [←mul_div_assoc,mul_one] at dev
    have nd : 0 ≤ (D:ℝ)/(K:ℝ)^D := by positivity
    obtain ⟨l,u⟩ := abs_le.mp dev
    constructor <;> linarith
  let z : ℤ := (∑ i, m i*p i)-a*q
  have j : (form m y - a)*q = (z:ℝ) := by
    unfold form y z
    push_cast
    rw [sub_mul,sum_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    field_simp
  have z0 : z=0 := by
    by_contra h
    have he : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs h
    rw [←j,abs_mul,abs_of_pos qr] at he
    exact (not_lt.mpr he) ((lt_div_iff₀ qr).mp e)
  rw [z0,Int.cast_zero] at j
  exact sub_eq_zero.mp ((mul_eq_zero.mp j).resolve_right qr.ne')

#print axioms dirichlet
#print axioms onPlane
end PCBoxes
