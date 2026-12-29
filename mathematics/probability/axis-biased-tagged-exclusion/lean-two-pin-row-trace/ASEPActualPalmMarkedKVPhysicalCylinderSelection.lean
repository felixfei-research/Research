import ASEPActualPalmMarkedRealPhysicalResolvent
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

def actualPalmMarkedKVMass (n:ℕ):ℝ:=((n:ℝ)+1)⁻¹

theorem actualPalmMarkedKVMassPositive (n:ℕ):0<actualPalmMarkedKVMass n:=by unfold actualPalmMarkedKVMass;positivity

theorem actualPalmMarkedKVMassLimit:Tendsto actualPalmMarkedKVMass atTop (nhdsWithin 0 (Ioi 0)):=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall fun n=>actualPalmMarkedKVMassPositive n⟩
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem actualPalmTaggedKVRealCylinderSelection (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2):
    ∃(V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0),
      (∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)∧
      ∀n,dist (actualPalmCylinderLp (V n) (g n) (hg n),actualPalmCylinderGeneratorLp ρ p (V n) (g n) (hg n))
        (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (actualPalmMarkedKVMass n) (actualPalmMarkedKVMassPositive n) (actualPalmTaggedDriftCloud ρ p k))<
         (actualPalmMarkedKVMass n)^2:=by
  let a:=fun n=>actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (actualPalmMarkedKVMass n) (actualPalmMarkedKVMassPositive n) (actualPalmTaggedDriftCloud ρ p k)
  have H:∀n:ℕ,∃(V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0),
      (∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)∧
      dist (actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ p V g hg) (a n)<(actualPalmMarkedKVMass n)^2:=by
    intro n
    obtain ⟨V,g,hg,hR,hA⟩:=actualPalmTaggedPhysicalResolventRealCylinderApproximation ρ hρ hρ1 p hp hpos _ (actualPalmMarkedKVMassPositive n) k
    obtain ⟨m,hm⟩:=(Metric.tendsto_nhds.mp hA _ (sq_pos_of_pos (actualPalmMarkedKVMassPositive n))).exists
    exact ⟨V m,g m,hg m,hR m,hm⟩
  choose V g hg hR hA using H
  exact ⟨V,g,hg,hR,hA⟩

#print axioms actualPalmMarkedKVMassPositive
#print axioms actualPalmMarkedKVMassLimit
#print axioms actualPalmTaggedKVRealCylinderSelection
end
end ASEPTwoPin
