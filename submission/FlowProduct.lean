import FlowRows

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {x : Ratios (n+1)} {b N M β : ℝ}


def ratios (x : Ratios (n+1)) (b : ℝ) : Ratios (n+1) := fun i => x i / b

def alpha (x : Ratios (n+1)) (b M ξ : ℝ) :=
  (∏ i, rowHeight (x i) M ξ)*rowHeight b M ξ

def flowCost (x : Ratios (n+1)) (b : ℝ) :=
  (∏ i, rowCost (x i))*rowCost b

def normalized (r : Ratios (n+1)) (N β t : ℝ) :=
  (∏ i, heightTest N β (t*r i))*heightTest N β t

theorem alphaPositive (hx : ∀ i, 0<x i) (hb : 0<b) (hm : 0<M) (ξ : ℝ) :
    0<alpha x b M ξ := by
  have p (a : ℝ) (h : 0<a) : 0<rowHeight a M ξ := maxPositive (by positivity) _
  exact mul_pos (prod_pos (fun i _ => p _ (hx i))) (p _ hb)

theorem alphaContinuous (hx : ∀ i, 0<x i) (hb : 0<b) (hm : 0<M) (β : ℝ) :
    Continuous (fun ξ => alpha x b M ξ ^ β) := by
  have p (a : ℝ) (h : 0<a) : Continuous (rowHeight a M) :=
    (maxContinuous (by positivity : 0<M/Real.sqrt a)).comp (continuous_const.mul continuous_id)
  have c : Continuous (alpha x b M) :=
    (continuous_finsetProd _ (fun i _ => p _ (hx i))).mul (p _ hb)
  exact c.rpow_const (fun ξ => .inl (alphaPositive hx hb hm ξ).ne')

theorem alphaEven (hx : ∀ i, 0<x i) (hb : 0<b) (hm : 0<M) (ξ : ℝ) :
    alpha x b M (-ξ) = alpha x b M ξ := by
  have p (a : ℝ) (h : 0<a) : rowHeight a M (-ξ)=rowHeight a M ξ := by
    rw [rowHeight,rowHeight,mul_neg,maxEven (by positivity)]
  rw [alpha,alpha,p b hb]
  exact congrArg (· * rowHeight b M ξ) (prod_congr rfl (fun i _ => p _ (hx i)))

theorem flowCostPositive (hx : ∀ i, 0<x i) (hb : 0<b) : 0<flowCost x b :=
  mul_pos (prod_pos (fun i _ => by have := hx i;unfold rowCost;positivity))
    (by unfold rowCost;positivity)

theorem alphaBound (hx : ∀ i, 0<x i) (hb : 0<b) (h : 0<N)
    (lo : N≤M) (hi : M≤2*N) (z : 0≤β) (ξ : ℝ) :
    alpha x b M ξ ^ β ≤ flowCost x b ^ β * normalized (ratios x b) N β (b*ξ) := by
  have hm := h.trans_le lo
  have p (i : Fin (n+1)) : 0<rowHeight (x i) M ξ := by
    have := hx i
    exact maxPositive (by positivity) _
  have u (i : Fin (n+1)) :
      rowHeight (x i) M ξ ≤ rowCost (x i)*latticeMax N (b*ξ*ratios x b i) := by
    rw [show b*ξ*ratios x b i=x i*ξ by unfold ratios;field_simp]
    exact rowCompare (hx i) h lo hi _
  have l := prod_le_prod₀ (s:=univ) (fun i _ => (p i).le) (fun i _ => u i)
  have r := mul_le_mul l (rowCompare hb h lo hi (b*ξ)) (maxPositive (by positivity) _).le
    ((prod_pos (fun i _ => p i)).le.trans l)
  rw [prod_mul_distrib,mul_mul_mul_comm] at r
  apply (Real.rpow_le_rpow (alphaPositive hx hb hm ξ).le r z).trans
  have k (i : Fin (n+1)) := maxPositive h (b*ξ*ratios x b i)
  have c := (flowCostPositive hx hb).le
  unfold flowCost at c
  rw [Real.mul_rpow c
    (mul_nonneg (prod_nonneg (fun i _ => (k i).le)) (maxPositive h _).le),
    Real.mul_rpow (prod_nonneg (fun i _ => (k i).le)) (maxPositive h _).le,
    ←Real.finsetProd_rpow _ _ (fun i _ => (k i).le)]
  exact le_rfl

#print axioms alphaPositive
#print axioms alphaContinuous
#print axioms alphaEven
#print axioms flowCostPositive
#print axioms alphaBound
end BoxCount
