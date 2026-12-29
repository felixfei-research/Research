import ASEPFiniteRangeTagReverseEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeTrueCylinderPhysicalEnergy (ρ:ℝ) (S:Finset Site) (p:Site→ℝ)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):ℝ:=
  -2*(inner ℂ (actualPalmCylinderLp V g hG) (asepFiniteRangeCylinderGeneratorLp ρ S p V g hG)).re

theorem asepFiniteRangeTrueCylinderPhysicalEnergyExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p V g hG=
      ∑z∈S,p z*((∑x∈actualPalmBulkAffectedSites V z,asepFiniteRangeCylinderBulkArrowMass ρ V g hG z x)+
        asepFiniteRangeCylinderTagNorm ρ V g hG z^2):=by
  have H:=asepFiniteRangeActualPhysicalArrowEnergyExact ρ hρ hρ1 S hS p hp V g hG (fun z=>actualPalmBulkAffectedSites V z) (fun _ _=>Finset.Subset.refl _)
  dsimp only at H
  simp_rw [asepFiniteRangeArrowBulkL2Coefficient ρ hρ hρ1 V g hG,asepFiniteRangeArrowTagL2Coefficient ρ hρ hρ1 V g hG] at H
  exact H.symm

theorem asepFiniteRangeTrueCylinderPhysicalEnergyNonneg (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    0≤asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p V g hG:=by
  rw [asepFiniteRangeTrueCylinderPhysicalEnergyExact ρ hρ hρ1 S hS p hp V g hG]
  exact Finset.sum_nonneg fun z _=>mul_nonneg (hp z) (add_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (sq_nonneg _))

theorem asepFiniteRangeTagPositiveLocalEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z) (z:Site) (hz:z∈S) (hzp:0<p z):
    ∀(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0),
      asepFiniteRangeCylinderTagNorm ρ V g hG z≤
        Real.sqrt (1/p z)*Real.sqrt (asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p V g hG):=by
  intro V g hG
  let E:=asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p V g hG
  let T:=asepFiniteRangeCylinderTagNorm ρ V g hG
  have hE:0≤E:=asepFiniteRangeTrueCylinderPhysicalEnergyNonneg ρ hρ hρ1 S hS p hp V g hG
  have H:p z*T z^2≤E:=by
    unfold E
    rw [asepFiniteRangeTrueCylinderPhysicalEnergyExact ρ hρ hρ1 S hS p hp V g hG]
    apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Finset.sum_nonneg (fun x _=>sq_nonneg ‖actualPalmCylinderLp _ _ (actualPalmBulkSiteOperatorSupport ρ V z x g hG)‖))) (hp z)).trans
    exact Finset.single_le_sum (f:=fun i=>p i*((∑x∈actualPalmBulkAffectedSites V i,asepFiniteRangeCylinderBulkArrowMass ρ V g hG i x)+T i^2)) (fun i _=>mul_nonneg (hp i) (add_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (sq_nonneg _))) hz
  rw [←Real.sqrt_mul (by positivity)]
  apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg (by positivity) hE)).mpr
  have H0: T z^2≤E/p z:=(le_div_iff₀ hzp).mpr (by simpa [mul_comm] using H)
  simpa [one_div,mul_comm,div_eq_mul_inv] using H0

theorem asepFiniteRangePuncturedLocalSwapEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤) (x y:Site) (hx:x≠0) (hy:y≠0):
    ∃C:ℝ,0≤C∧∀(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0),
      asepFiniteRangePhysicalSwapNorm (actualPalmCylinderLp V g hG) x y≤
        C*Real.sqrt (asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p V g hG):=by
  let A:=asepFiniteRangeSymPositiveSupport S p
  obtain ⟨C,hC,H⟩:=asepFiniteRangePuncturedSwapLeSupport A (asepFiniteRangeGeneratingPuncturedSupport S hS p hp hpos hgen x y hx hy)
  obtain ⟨K,hK,HK⟩:=asepFiniteRangeBulkSwapSupportPhysicalEnergy ρ hρ hρ1 S hS p hp
  refine ⟨Real.sqrt (C*K),Real.sqrt_nonneg _,fun V g hG=>?_⟩
  let E:=asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p V g hG
  have hE:0≤E:=asepFiniteRangeTrueCylinderPhysicalEnergyNonneg ρ hρ hρ1 S hS p hp V g hG
  let f:=actualPalmCylinderLp V g hG
  have H0:= (H f).trans (mul_le_mul_left' (HK V g hG) (ENNReal.ofReal C))
  rw [←mul_assoc,←ENNReal.ofReal_mul hC,←ENNReal.ofReal_mul (mul_nonneg hC hK)] at H0
  have H1:asepFiniteRangePhysicalSwapNorm f x y^2≤C*K*E:=(ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC hK) hE)).mp H0
  rw [←Real.sqrt_mul (mul_nonneg hC hK)]
  exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg (mul_nonneg hC hK) hE)).mpr H1

#print axioms asepFiniteRangeTrueCylinderPhysicalEnergyExact
#print axioms asepFiniteRangeTagPositiveLocalEnergy
#print axioms asepFiniteRangePuncturedLocalSwapEnergy
end
end ASEPTwoPin
