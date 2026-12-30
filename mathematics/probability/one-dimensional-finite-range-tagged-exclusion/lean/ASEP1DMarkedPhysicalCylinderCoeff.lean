import ASEP1DActualRankFluxL2Energy
import ASEPActualPalmCylinderEval
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def lineCylinderWindow (R:ℤ):Finset Site:=(orderPhysicalWindow R).map lineEmbedding
def lineWindowObservable (R:ℤ) (F:(ℤ→Bool)→ℝ) (c:({z:Site//z∈lineCylinderWindow R}→Bool)):ℂ:=
  (F (fun x=>if h:lineSite x∈lineCylinderWindow R then c ⟨lineSite x,h⟩ else false):ℂ)
def lineCylinderCoeff (ρ:ℝ) (R:ℤ) (F:(ℤ→Bool)→ℝ):Finset Site→ℂ:=
  actualCylinderCoefficientOfObservable ρ (Real.sqrt (ρ*(1-ρ))) (lineCylinderWindow R) (lineWindowObservable R F)
theorem lineCylinderCoeff_support (ρ:ℝ) (R:ℤ) (F:(ℤ→Bool)→ℝ):
    ∀B,¬B⊆lineCylinderWindow R→lineCylinderCoeff ρ R F B=0:=
  actualCylinderCoefficientSupport _ _ _ _
theorem lineCylinderCoeff_eval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (R:ℤ) (F:(ℤ→Bool)→ℝ)
    (hF:orderPhysicalSupport R F) (η:Site→Bool):
    actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (lineCylinderWindow R) (lineCylinderCoeff ρ R F) η=(F (lineConfig η):ℂ):=by
  have hχ:0<ρ*(1-ρ):=mul_pos hρ (by linarith)
  unfold lineCylinderCoeff
  rw [actualCylinderObservableReconstruct _ _ (Real.sqrt_pos.2 hχ) (Real.sq_sqrt hχ.le)]
  unfold lineWindowObservable
  congr 1
  apply hF
  intro x hx
  by_cases h0:x=0
  · simp [h0,palmOccupation]
  · have H:lineSite (squeeze x)∈lineCylinderWindow R:=Finset.mem_map.mpr ⟨squeeze x,Finset.mem_image.mpr ⟨x,by rw [Finset.mem_Icc,←abs_le];exact hx,rfl⟩,rfl⟩
    unfold palmOccupation
    rw [if_neg h0,if_neg h0]
    simp only [dif_pos H]
    rfl
#print axioms lineCylinderCoeff_support
#print axioms lineCylinderCoeff_eval
end
end ASEP1D
