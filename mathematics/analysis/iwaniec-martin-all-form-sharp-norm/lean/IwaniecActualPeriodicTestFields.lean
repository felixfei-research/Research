import IwaniecActualGeometricTorusShift

/-! Genuine periodic C¹ directional test fields: every supplied jet
is tied to the derivative of the actual lifted field in a coordinate
direction. Translation descends to this exact test class and produces
the actual weak value and formal-adjoint test vectors in Haar L². -/
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {d : Type*} [Fintype d] [DecidableEq d]

def actualTorusFold (x : d→ℝ) : ActualTorus d := fun j=>(x j : UnitAddCircle)

theorem actualTorusFold_add (x y : d→ℝ) :
    actualTorusFold (x+y)=actualTorusFold x+actualTorusFold y := by
  funext j
  change ((x j+y j:ℝ):UnitAddCircle) = (x j:UnitAddCircle)+(y j:UnitAddCircle)
  exact AddCircle.coe_add (p := (1:ℝ)) _ _

theorem actualTorusFold_surjective : Function.Surjective (actualTorusFold (d:=d)) := by
  intro y
  classical
  have h (j : d) : ∃ x : ℝ,(x:UnitAddCircle)=y j := Quotient.exists_rep _
  exact ⟨fun j=>Classical.choose (h j),funext (fun j=>Classical.choose_spec (h j))⟩

theorem actualTorusFold_continuous : Continuous (actualTorusFold (d:=d)) := by
  apply continuous_pi
  intro j
  exact (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply j)

def actualTorusTranslateContinuous (y : ActualTorus d) : C(ActualTorus d,ActualTorus d) :=
  ⟨fun x=>x+y, continuous_id.add continuous_const⟩

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

structure ActualTorusC1Test (d : Type*) [Fintype d] [DecidableEq d]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  value : C(ActualTorus d,E)
  jet : d→C(ActualTorus d,E)
  derivative : ∀ (x : d→ℝ) (j : d),
    HasDerivAt (fun t : ℝ=>value (actualTorusFold (x+t • (Pi.single (M := fun _ : d => ℝ) j (1:ℝ) : d→ℝ))))
      (jet j (actualTorusFold x)) 0

def actualTranslatedTest (y : ActualTorus d) (φ : ActualTorusC1Test d E) : ActualTorusC1Test d E where
  value := φ.value.comp (actualTorusTranslateContinuous y)
  jet j := (φ.jet j).comp (actualTorusTranslateContinuous y)
  derivative x j := by
    obtain ⟨u,hu⟩ := actualTorusFold_surjective y
    have h := φ.derivative (x+u) j
    convert h using 1
    · funext t
      change φ.value (actualTorusFold (x+t • (Pi.single (M := fun _ : d => ℝ) j (1:ℝ) : d→ℝ))+y)=
        φ.value (actualTorusFold ((x+u)+t • (Pi.single (M := fun _ : d => ℝ) j (1:ℝ) : d→ℝ)))
      rw [←hu,←actualTorusFold_add]
      congr 1
      abel
    · change φ.jet j (actualTorusFold x+y)=φ.jet j (actualTorusFold (x+u))
      rw [actualTorusFold_add,hu]

def torusContinuousL2 : C(ActualTorus d,E)→L[ℝ] H2 (actualTorusHaar d) E :=
  ContinuousMap.toLp 2 (actualTorusHaar d) ℝ

def actualWeakTestValue (φ : ActualTorusC1Test d E) : H2 (actualTorusHaar d) E :=
  torusContinuousL2 φ.value

def actualWeakTestAdjointContinuous (A : d→E→L[ℝ]U) (φ : ActualTorusC1Test d E) :
    C(ActualTorus d,U) :=
  ⟨fun x=>-∑ j,A j (φ.jet j x), (continuous_finset_sum _ (fun j _=>(A j).continuous.comp (φ.jet j).continuous)).neg⟩

def actualWeakTestAdjoint (A : d→E→L[ℝ]U) (φ : ActualTorusC1Test d E) : H2 (actualTorusHaar d) U :=
  torusContinuousL2 (actualWeakTestAdjointContinuous A φ)

theorem actualTorusShift_continuousL2 (y : ActualTorus d) (f : C(ActualTorus d,E)) :
    actualTorusShift y (torusContinuousL2 f)=torusContinuousL2 (f.comp (actualTorusTranslateContinuous y)) := by
  apply Lp.ext
  have hf : (torusContinuousL2 f : ActualTorus d→E)=ᵐ[actualTorusHaar d] f :=
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (actualTorusHaar d) f
  have hg : (torusContinuousL2 (f.comp (actualTorusTranslateContinuous y)) : ActualTorus d→E)=ᵐ[actualTorusHaar d]
      (f.comp (actualTorusTranslateContinuous y)) :=
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (actualTorusHaar d) _
  have hshift := hf.comp_tendsto (actualTorusTranslation_preserving y).quasiMeasurePreserving.tendsto_ae
  filter_upwards [actualTorusShift_rep y (torusContinuousL2 f),hshift,hg] with x h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

theorem actualWeakTestValue_translated (y : ActualTorus d) (φ : ActualTorusC1Test d E) :
    actualTorusShift y (actualWeakTestValue φ)=actualWeakTestValue (actualTranslatedTest y φ) :=
  actualTorusShift_continuousL2 y φ.value

theorem actualWeakTestAdjoint_translated (A : d→E→L[ℝ]U) (y : ActualTorus d) (φ : ActualTorusC1Test d E) :
    actualTorusShift y (actualWeakTestAdjoint A φ)=actualWeakTestAdjoint A (actualTranslatedTest y φ) := by
  unfold actualWeakTestAdjoint
  rw [actualTorusShift_continuousL2]
  congr 1

#print axioms IwaniecMartin.actualTorusFold_add
#print axioms IwaniecMartin.actualTorusFold_surjective
#print axioms IwaniecMartin.actualTorusFold_continuous
#print axioms IwaniecMartin.actualTorusShift_continuousL2
#print axioms IwaniecMartin.actualWeakTestValue_translated
#print axioms IwaniecMartin.actualWeakTestAdjoint_translated
end IwaniecMartin

