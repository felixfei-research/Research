import ASEPFiniteRangeInfiniteSupSemigroup
import ASEPActualPalmCylinderSupVector
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeSupCylinderPower (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (k:ℕ):actualPalmCylinderSupClosure:=
  actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ)))
    (asepFiniteRangeCylinderIterate ρ D p V g k).1 (asepFiniteRangeCylinderIterate ρ D p V g k).2

theorem asepFiniteRangeSupCylinderPowerBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (V:Finset Site) (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (hm:V.card≤2*m)
    (M:ℝ) (hM:∀η,‖actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η‖≤M) (k:ℕ):
    ‖asepFiniteRangeSupCylinderPower ρ D p V g k‖≤((8*(∑i∈D,p i))^k*((m+k).factorial:ℝ)/(m.factorial:ℝ))*M:=by
  obtain ⟨n,hn⟩:=(asepFiniteRangeArrowSquareCutoffPowerEventually ρ hρ hρ1 D p V g hG k).exists
  have hC:0≤8*(∑i∈D,p i):=mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  have hMn:0≤M:=(norm_nonneg _).trans (hM (fun _=>false))
  rw [←Submodule.norm_coe]
  apply lp.norm_le_of_forall_le (by positivity)
  intro η
  rw [show ((asepFiniteRangeSupCylinderPower ρ D p V g k):ActualPalmBoundedObservable) η=
    actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeCylinderIterate ρ D p V g k).1 (asepFiniteRangeCylinderIterate ρ D p V g k).2 η from rfl,←congrFun hn η]
  exact asepFiniteRangeLocalGeneratorFactorialSup D p hp _ k m V hm _ (actualPalmCylinderEvalObservableSupport ρ _ V g) M hM η

#print axioms asepFiniteRangeSupCylinderPowerBound
end
end ASEPTwoPin
