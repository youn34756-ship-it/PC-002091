import MeshError

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

abbrev ScoreIndex (n l : ℕ) :=
  ProductCode n (2^l) × Option (Fin (2^depthAt n l+1))

variable {n l : ℕ}

def scoreValue (i : ScoreIndex n l) (x : Ratios (n+1)) :=
  match i.2 with
  | none => earlyScore (decodeFactors i.1) (readLetter i.1.2) (startTime l) 1 x
  | some j => ‖deviation (decodeFactors i.1) (readLetter i.1.2) 1 (1+j.val*timeStep n l) x‖

def gridScore (n l : ℕ) (x : Ratios (n+1)) :=
  univ.sup' univ_nonempty fun i : ScoreIndex n l => scoreValue i x

theorem scoreLe (i : ScoreIndex n l) (x : Ratios (n+1)) :
    scoreValue i x ≤ gridScore n l x := le_sup' (fun i => scoreValue i x) (mem_univ _)

theorem scoreEq (n l : ℕ) (x : Ratios (n+1)) :
    ∃ i : ScoreIndex n l, gridScore n l x = scoreValue i x := by
  obtain ⟨i,_,h⟩ := exists_mem_eq_sup' univ_nonempty (fun i : ScoreIndex n l => scoreValue i x)
  exact ⟨i,h⟩

theorem scoreBad {x : Ratios (n+1)} :
    scoreLevel n (2^l) ≤ gridScore n l x ↔ x ∈ badAt n l := by
  simp only [badAt,badSet,Set.mem_iUnion,excessive,Set.mem_ofPred_eq]
  constructor
  · intro e
    obtain ⟨⟨w,j⟩,r⟩ := scoreEq n l x
    rw [r] at e
    refine ⟨w,?_⟩
    cases j with
    | none => exact Or.inl e
    | some j => exact Or.inr ⟨j.val,Nat.le_of_lt_succ j.isLt,e⟩
  · rintro ⟨w,u|⟨j,hj,u⟩⟩
    · exact u.trans (scoreLe (n:=n) (l:=l) (w,none) x)
    · exact u.trans (scoreLe (n:=n) (l:=l) (w,some ⟨j,Nat.lt_succ_of_le hj⟩) x)

theorem stepTimes (n l : ℕ) (j : ℕ) (h : j≤2^depthAt n l) :
    1≤1+(j:ℝ)*timeStep n l ∧ 1+(j:ℝ)*timeStep n l≤rangeBound n l := by
  have u : 0≤timeStep n l := by unfold timeStep;positivity
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  apply le_trans _ (timeCap n l)
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) u

theorem earlyTimes (n l : ℕ) :
    0≤startTime l ∧ startTime l≤1 ∧ 1≤rangeBound n l := by
  have h := stepTimes n l 0 (Nat.zero_le _)
  refine ⟨by unfold startTime;positivity,?_,h.1.trans h.2⟩
  unfold startTime
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))

#print axioms scoreLe
#print axioms scoreEq
#print axioms scoreBad
#print axioms stepTimes
#print axioms earlyTimes
end BoxCount
