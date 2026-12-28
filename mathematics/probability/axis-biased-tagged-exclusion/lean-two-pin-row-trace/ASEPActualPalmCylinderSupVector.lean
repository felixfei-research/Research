import ASEPActualPalmSupClosureL2Map
import ASEPActualPalmGeneratorConstantMean
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmSupCylinderVector (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ):actualPalmCylinderSubmodule:=
  ⟨actualPalmBoundedOf (actualCylinderEval ρ s V g) (actualPalmCylinderUniformBound ρ s V g)
    (actualPalmCylinderUniformBoundEval ρ s V g),⟨V,actualPalmCylinderEvalObservableSupport ρ s V g⟩⟩

def actualPalmSupCylinderClosedVector (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ):actualPalmCylinderSupClosure:=
  actualPalmCylinderSupInclusion (actualPalmSupCylinderVector ρ s V g)

theorem actualPalmSupCylinderClosedVectorEval (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (η:Site→Bool):
    (actualPalmSupCylinderClosedVector ρ s V g:ActualPalmBoundedObservable) η=actualCylinderEval ρ s V g η:=rfl

theorem actualPalmSupCylinderClosedVectorL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    actualPalmSupClosureL2Map ρ hρ hρ1 (actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g)=
      actualPalmCylinderLp V g hG:=by
  unfold actualPalmSupCylinderClosedVector
  rw [actualPalmSupClosureL2MapCylinder]
  exact actualPalmSupCylinderCoeffLpExact ρ hρ hρ1 _ V g hG rfl

def actualPalmSupCylinderPower (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (k:ℕ):actualPalmCylinderSupClosure:=
  actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ)))
    (actualPalmCylinderIterate ρ p V g k).1 (actualPalmCylinderIterate ρ p V g k).2

theorem actualPalmSupCylinderPowerBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (V:Finset Site) (m d:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (hd:actualDegreeAtMost d g) (hm:V.card≤2*m)
    (M:ℝ) (hM:∀η,‖actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η‖≤M) (k:ℕ):
    ‖actualPalmSupCylinderPower ρ p V g k‖≤((8*(∑i:Fin 4,p i))^k*((m+k).factorial:ℝ)/(m.factorial:ℝ))*M:=by
  obtain ⟨n,hn⟩:=(actualPalmArrowSquareCutoffPowerEventually ρ hρ hρ1 p V d g hG hd k).exists
  have hC:0≤8*(∑i:Fin 4,p i):=mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  have hMn:0≤M:=(norm_nonneg _).trans (hM (fun _=>false))
  rw [←Submodule.norm_coe]
  apply lp.norm_le_of_forall_le (by positivity)
  intro η
  rw [show ((actualPalmSupCylinderPower ρ p V g k):ActualPalmBoundedObservable) η=
    actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmCylinderIterate ρ p V g k).1 (actualPalmCylinderIterate ρ p V g k).2 η from rfl,←congrFun hn η]
  exact actualPalmLocalGeneratorFactorialSup p hp _ k m V hm _ (actualPalmCylinderEvalObservableSupport ρ _ V g) M hM η

#print axioms actualPalmSupCylinderClosedVectorL2
#print axioms actualPalmSupCylinderPowerBound
end
end ASEPTwoPin
