import ASEPFiniteRangeGlobalTruePhysicalFormComparison
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeUnitPositiveGenerates (D:Finset Site) (hU:asepFiniteRangeUnitSupport⊆D)
    (p:Site→ℝ) (hpos:∀z∈asepFiniteRangeUnitSupport,0<p z):
    AddSubgroup.closure ({z:Site|z∈D∧0<p z}:Set Site)=⊤:=by
  let K:=AddSubgroup.closure ({z:Site|z∈D∧0<p z}:Set Site)
  have hx:((1,0):Site)∈K:=AddSubgroup.subset_closure ⟨hU (by decide),hpos _ (by decide)⟩
  have hy:((0,1):Site)∈K:=AddSubgroup.subset_closure ⟨hU (by decide),hpos _ (by decide)⟩
  apply top_unique
  intro x _
  have H:=K.add_mem (K.zsmul_mem hx x.1) (K.zsmul_mem hy x.2)
  have he:x.1 • ((1,0):Site)+x.2 • ((0,1):Site)=x:=by
    apply Prod.ext <;> simp [zsmul_eq_mul]
  rw [he] at H
  exact H

theorem asepFiniteRangeMatchedRateGenerates (D:Finset Site) (hU:asepFiniteRangeUnitSupport⊆D)
    (p:Site→ℝ) (R0:ℝ) (hR0:∀k,|asepFiniteRangeRateMean D p k|/2<R0):
    AddSubgroup.closure ({z:Site|z∈D∧0<(asepFiniteRangeMatchedRateData D hU p R0 hR0).rate z}:Set Site)=⊤:=
  asepFiniteRangeUnitPositiveGenerates D hU _ (fun z hz=>(asepMatchedNearestRatePositive _ _ hR0 z).2 hz)

theorem asepFiniteRangeActualPhysicalFormEquivalence (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D E:Finset Site) (hD:∀z∈D,z≠0) (hE:∀z∈E,z≠0)
    (p:ASEPFiniteRangePositiveRate D) (q:ASEPFiniteRangePositiveRate E)
    (hp:AddSubgroup.closure ({z:Site|z∈D∧0<p.rate z}:Set Site)=⊤)
    (hq:AddSubgroup.closure ({z:Site|z∈E∧0<q.rate z}:Set Site)=⊤):
    ∃K:ℝ,1≤K∧∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 E hE q f∧
      asepFiniteRangeRateCoreEnergy ρ hρ hρ1 E hE q f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f:=by
  obtain ⟨A,hA,HA⟩:=asepFiniteRangeRateCoreEnergyCompareGenerating ρ hρ hρ1 E D hE hD q p hq
  obtain ⟨B,hB,HB⟩:=asepFiniteRangeRateCoreEnergyCompareGenerating ρ hρ hρ1 D E hD hE p q hp
  let K:=1+A+B
  have hK:1≤K:=by unfold K;linarith
  have hAK:A≤K^2:=by unfold K;nlinarith [sq_nonneg A,sq_nonneg B,mul_nonneg hA hB]
  have hBK:B≤K^2:=by unfold K;nlinarith [sq_nonneg A,sq_nonneg B,mul_nonneg hA hB]
  refine ⟨K,hK,fun f=>?_⟩
  obtain ⟨V,hV⟩:=f.property
  have hEp:=asepFiniteRangeTrueCylinderPhysicalEnergyNonneg ρ hρ hρ1 D hD p.rate p.nonneg V f.1 hV
  have hEq:=asepFiniteRangeTrueCylinderPhysicalEnergyNonneg ρ hρ hρ1 E hE q.rate q.nonneg V f.1 hV
  rw [←asepFiniteRangeRateCoreEnergyCylinderExact ρ hρ hρ1 D hD p f V hV] at hEp
  rw [←asepFiniteRangeRateCoreEnergyCylinderExact ρ hρ hρ1 E hE q f V hV] at hEq
  exact ⟨(HA f).trans (mul_le_mul_of_nonneg_right hAK (by linarith only [hEq])),
    (HB f).trans (mul_le_mul_of_nonneg_right hBK (by linarith only [hEp]))⟩

theorem asepFiniteRangeActualMatchedPhysicalFormEquivalence (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (hU:asepFiniteRangeUnitSupport⊆D) (p:ASEPFiniteRangePositiveRate D)
    (R0:ℝ) (hR0:∀k,|asepFiniteRangeRateMean D p.rate k|/2<R0)
    (hp:AddSubgroup.closure ({z:Site|z∈D∧0<p.rate z}:Set Site)=⊤):
    let c:=asepFiniteRangeMatchedRateData D hU p.rate R0 hR0
    ∃K:ℝ,1≤K∧∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f∧
      asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f:=
  asepFiniteRangeActualPhysicalFormEquivalence ρ hρ hρ1 D D hD hD p _ hp (asepFiniteRangeMatchedRateGenerates D hU p.rate R0 hR0)

#print axioms asepFiniteRangeUnitPositiveGenerates
#print axioms asepFiniteRangeActualPhysicalFormEquivalence
#print axioms asepFiniteRangeActualMatchedPhysicalFormEquivalence
end
end ASEPTwoPin
