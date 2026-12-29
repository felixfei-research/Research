import ASEPFiniteRangeBulkSwapGlobalComparison
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeCylinderBulkArrowMass (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (z x:Site):ℝ:=
  ‖actualPalmCylinderLp _ _ (actualPalmBulkSiteOperatorSupport ρ V z x g hG)‖^2

theorem asepFiniteRangeCylinderBulkArrowOutside (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (z x:Site) (hx:x∉actualPalmBulkAffectedSites V z):
    asepFiniteRangeCylinderBulkArrowMass ρ V g hG z x=0:=by
  have H:=actualPalmBulkSiteOperatorOutside ρ V z x g hG hx
  unfold asepFiniteRangeCylinderBulkArrowMass
  have h0:actualPalmCylinderLp _ _ (actualPalmBulkSiteOperatorSupport ρ V z x g hG)=0:=by
    apply lp.ext
    funext B
    exact congrFun H B
  rw [h0,norm_zero];norm_num

theorem asepFiniteRangeBulkPhysicalDirectionBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (z:Site) (hz:z∈S):
    ENNReal.ofReal (p z)*(∑'x,ENNReal.ofReal (asepFiniteRangeCylinderBulkArrowMass ρ V g hG z x))≤
      ENNReal.ofReal (-2*(inner ℂ (actualPalmCylinderLp V g hG) (asepFiniteRangeCylinderGeneratorLp ρ S p V g hG)).re):=by
  let T:=fun i=>actualPalmBulkAffectedSites V i
  let M:=asepFiniteRangeCylinderBulkArrowMass ρ V g hG
  have h:=asepFiniteRangeActualPhysicalArrowEnergyExact ρ hρ hρ1 S hS p hp V g hG T (fun _ _=>Finset.Subset.refl _)
  dsimp only at h
  simp_rw [asepFiniteRangeArrowBulkL2Coefficient ρ hρ hρ1 V g hG,asepFiniteRangeArrowTagL2Coefficient ρ hρ hρ1 V g hG] at h
  let J:=fun i=>‖actualPalmCylinderLp _ _ (asepFiniteRangeTagMarkSupport ρ V i g hG)‖^2
  change (∑i∈S,p i*((∑x∈T i,M i x)+J i))=-2*(inner ℂ (actualPalmCylinderLp V g hG) (asepFiniteRangeCylinderGeneratorLp ρ S p V g hG)).re at h
  rw [←h,tsum_eq_sum (s:=T z) (by intro x hx;rw [asepFiniteRangeCylinderBulkArrowOutside ρ V g hG z x hx,ENNReal.ofReal_zero])]
  rw [←ENNReal.ofReal_sum_of_nonneg (f:=M z) (fun x _=>sq_nonneg _),←ENNReal.ofReal_mul (hp z)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (hp z)).trans
    (Finset.single_le_sum (f:=fun i=>p i*((∑x∈T i,M i x)+J i)) (fun i _=>mul_nonneg (hp i)
      (add_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (sq_nonneg _))) hz)

theorem asepFiniteRangeBulkSwapDirectionMassSymm (f:GlobalCloudL2) (z:Site):
    asepFiniteRangeBulkSwapDirectionMass f (-z)=asepFiniteRangeBulkSwapDirectionMass f z:=by
  unfold asepFiniteRangeBulkSwapDirectionMass
  rw [←(Equiv.addRight z).tsum_eq (asepFiniteRangeBulkSwapMassTerm f (-z))]
  apply tsum_congr
  intro x
  change asepFiniteRangeBulkSwapMassTerm f (-z) (x+z)=asepFiniteRangeBulkSwapMassTerm f z x
  unfold asepFiniteRangeBulkSwapMassTerm
  rw [show x+z+ -z=x by abel]
  by_cases h:x≠0∧x+z≠0
  · rw [if_pos h.symm,if_pos h]
    unfold asepFiniteRangePhysicalSwapNorm
    rw [actualSwapLpNormSymm]
  · rw [if_neg (fun H=>h H.symm),if_neg h]

#print axioms asepFiniteRangeBulkPhysicalDirectionBound
#print axioms asepFiniteRangeBulkSwapDirectionMassSymm
end
end ASEPTwoPin
