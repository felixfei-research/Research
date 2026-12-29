import ASEPFiniteRangeGlobalTagPhysicalFormComparison
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeGlobalTruePhysicalFormComparison (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S D:Finset Site) (hS:∀z∈S,z≠0) (hD:∀z∈D,z≠0)
    (p q:Site→ℝ) (hp:∀z,0≤p z) (hq:∀z,0≤q z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤):
    ∃C:ℝ,0≤C∧∀(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0),
      asepFiniteRangeTrueCylinderPhysicalEnergy ρ D q V g hG≤C*asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p V g hG:=by
  obtain ⟨A,hA,HA⟩:=asepFiniteRangeGlobalBulkPhysicalFormComparison ρ hρ hρ1 S D hS p q hp hq hpos hgen
  obtain ⟨B,hB,HB⟩:=asepFiniteRangeGlobalTagPhysicalFormComparison ρ hρ hρ1 S D hS p q hp hq hpos hgen
  refine ⟨A+B,add_nonneg hA hB,fun V g hG=>?_⟩
  rw [asepFiniteRangeTrueCylinderPhysicalEnergyExact ρ hρ hρ1 D hD q hq V g hG]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,add_mul]
  exact add_le_add (HA V g hG) (HB V g hG)

theorem asepFiniteRangeRateCoreEnergyCylinderExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p:ASEPFiniteRangePositiveRate D)
    (f:asepFiniteRangeCommonCylinderCore) (V:Finset Site) (hV:∀B,¬B⊆V→f.1 B=0):
    2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f=
      asepFiniteRangeTrueCylinderPhysicalEnergy ρ D p.rate V f.1 hV:=by
  let a:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V f.1 hV,asepFiniteRangeCylinderGeneratorLp ρ D p.rate V f.1 hV)
  have ha:a∈(asepFiniteRangeCylinderGraph ρ D p.rate).topologicalClosure:=
    (asepFiniteRangeCylinderGraph ρ D p.rate).le_topologicalClosure (Submodule.subset_span ⟨V,f.1,hV,rfl⟩)
  let b:GlobalCloudL2×GlobalCloudL2:=(asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p.rate p.nonneg p.positive f).1
  have hb:b∈(asepFiniteRangeCylinderGraph ρ D p.rate).topologicalClosure:=(asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p.rate p.nonneg p.positive f).2
  have H:a.1=b.1:=by
    change actualPalmCylinderLp V f.1 hV=(asepFiniteRangeCommonCylinderGraphExists ρ D p.rate f).choose.1
    rw [(asepFiniteRangeCommonCylinderGraphExists ρ D p.rate f).choose_spec.2]
    apply lp.ext;rfl
  have H2:=asepFiniteRangeClosedGraphSecondUnique ρ hρ hρ1 D hD p.rate p.nonneg p.positive a b ha hb H
  have he:a=b:=Prod.ext H H2
  change 2*actualPalmGraphEnergy b=_
  rw [←he]
  unfold actualPalmGraphEnergy asepFiniteRangeTrueCylinderPhysicalEnergy a
  ring

theorem asepFiniteRangeRateCoreEnergyCompareGenerating (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S D:Finset Site) (hS:∀z∈S,z≠0) (hD:∀z∈D,z≠0) (p:ASEPFiniteRangePositiveRate S) (q:ASEPFiniteRangePositiveRate D)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p.rate z}:Set Site)=⊤):
    ∃C:ℝ,0≤C∧∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD q f≤
      C*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 S hS p f:=by
  obtain ⟨C,hC,H⟩:=asepFiniteRangeGlobalTruePhysicalFormComparison ρ hρ hρ1 S D hS hD p.rate q.rate p.nonneg q.nonneg p.positive hgen
  refine ⟨C,hC,fun f=>?_⟩
  obtain ⟨V,hV⟩:=f.property
  have H0:=H V f.1 hV
  rw [←asepFiniteRangeRateCoreEnergyCylinderExact ρ hρ hρ1 D hD q f V hV,
      ←asepFiniteRangeRateCoreEnergyCylinderExact ρ hρ hρ1 S hS p f V hV] at H0
  linarith only [H0]

#print axioms asepFiniteRangeGlobalTruePhysicalFormComparison
#print axioms asepFiniteRangeRateCoreEnergyCylinderExact
#print axioms asepFiniteRangeRateCoreEnergyCompareGenerating
end
end ASEPTwoPin
