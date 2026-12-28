import TilingDifference

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]


structure QuadraticPhase (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  value : E → ℝ
  diff : E →L[ℝ] E →L[ℝ] ℝ
  correct : ∀ x, HasFDerivAt value (diff x) x

def twist (Q : QuadraticPhase E) (s : ℝ) (f : SchwartzMap E F) :=
  fun x => phase (s*Q.value x) • f x

def slopeWeight (Q : QuadraticPhase E) (f : SchwartzMap E F) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.smulRightL ℝ E F).flip
    Q.diff.hasTemperateGrowth f

def rate (s : ℝ) : ℂ := 2*Real.pi*Complex.I*s

omit [IsScalarTower ℝ ℂ F] in
theorem twistNorm (Q : QuadraticPhase E) (s : ℝ) (f : SchwartzMap E F) (x : E) :
    ‖twist Q s f x‖=‖f x‖ := by
  rw [twist,norm_smul,norm_phase,one_mul]

theorem twistD (Q : QuadraticPhase E) (s : ℝ) (f : SchwartzMap E F) (x : E) :
    HasFDerivAt (twist Q s f)
      (twist Q s (SchwartzMap.fderivCLM ℝ E F f) x +
        rate s • twist Q s (slopeWeight Q f) x) x := by
  have e := (Complex.ofRealCLM.hasFDerivAt.comp x ((Q.correct x).const_mul s))
  have v := (e.const_mul (2*Real.pi*Complex.I)).cexp.smul (f.hasFDerivAt x)
  convert v using 1
  · rfl
  ext y
  simp [slopeWeight,twist,phase,rate]
  rw [←IsScalarTower.algebraMap_smul ℂ (Q.diff x y) (f x),smul_smul,smul_smul]
  rw [show algebraMap ℝ ℂ (Q.diff x y) = (↑(Q.diff x y):ℂ) from rfl]
  congr 1
  ring

#print axioms twistNorm
#print axioms twistD
end BoxCount
