import EscapeScales

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {x : Ratios (n+1)} {b N M β : ℝ}


theorem evenWindow {a L : ℝ} (ha : 0≤a) (h : a≤L)
    {f : ℝ → ℝ} (c : Continuous f) (e : ∀ t, f (-t)=f t) :
    (∫ t in {t : ℝ | a < |t| ∧ |t|≤L}, f t) = 2*∫ t in a..L, f t := by
  have u : {t : ℝ | a < |t| ∧ |t|≤L}=Set.Ico (-L) (-a) ∪ Set.Ioc a L := by
    ext t
    simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_Ico,Set.mem_Ioc]
    rcases le_total 0 t with p|p
    · rw [abs_of_nonneg p]
      exact ⟨Or.inr,fun h => h.resolve_left (fun q => by linarith [q.2])⟩
    rw [abs_of_nonpos p]
    constructor
    · rintro ⟨j,k⟩
      exact Or.inl ⟨by linarith,by linarith⟩
    · rintro (⟨j,k⟩|⟨j,k⟩) <;> constructor <;> linarith
  have v : Disjoint (Set.Ico (-L) (-a)) (Set.Ioc a L) := by
    apply Set.disjoint_left.mpr
    intro t i j
    linarith [i.2,j.1]
  have w := intervalIntegral.integral_comp_neg (a:=a) (b:=L) f
  simp only [e] at w
  rw [u,setIntegral_union v measurableSet_Ioc (c.integrableOn_Icc.mono_set
    Set.Ico_subset_Icc_self) c.integrableOn_Ioc,integral_Ico_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (neg_le_neg h),←w,←intervalIntegral.integral_of_le h,two_mul]

def escapeIntegral (x : Ratios (n+1)) (b M L : ℝ) :=
  ∫ ξ in {ξ : ℝ | lowerCut M < |ξ| ∧ |ξ|≤L}, alpha x b M ξ ^ betaAt n

theorem escapeCompare (hx : ∀ i, 0<x i) (hb : 0<b) (h : 1≤N)
    (lo : N≤M) (hi : M≤2*N) {L : ℝ} (p : lowerCut M≤L) :
    escapeIntegral x b M L ≤
      2*(flowCost x b ^ betaAt n)*(1/b)*
      ∫ t in b*lowerCut M..b*L, normalized (ratios x b) N (betaAt n) t := by
  have hn : 0<N := by linarith
  have hm := hn.trans_le lo
  have c := alphaContinuous hx hb hm (betaAt n)
  have a : 0≤lowerCut M := by unfold lowerCut;positivity
  let f := normalized (ratios x b) N (betaAt n)
  have d : Continuous (fun ξ => (flowCost x b ^ betaAt n)*f (b*ξ)) :=
    continuous_const.mul ((normalizedBasic (ratios x b) h).1.comp (continuous_const.mul continuous_id))
  rw [escapeIntegral,evenWindow a p c (fun t => congrArg (fun r : ℝ => r ^ betaAt n)
    (alphaEven hx hb hm t))]
  have u := intervalIntegral.integral_mono_on (μ:=volume) p (c.intervalIntegrable _ _)
    (d.intervalIntegrable _ _) (fun ξ _ => alphaBound hx hb hn lo hi
      (by linarith [(betaInterval n).1] : 0≤betaAt n) ξ)
  apply (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ)≤2)).trans
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left f hb.ne',
    smul_eq_mul,one_div]
  unfold f
  exact le_of_eq (by ring)

#print axioms evenWindow
#print axioms escapeCompare
end BoxCount
