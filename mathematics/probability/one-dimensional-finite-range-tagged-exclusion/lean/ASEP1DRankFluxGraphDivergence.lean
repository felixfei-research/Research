import ASEP1DRankFluxGraphCauchy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def orderRerootMP (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (k:ℤ):
    MeasurePreserving (fun η=>orderReroot η k) (palmMeasure ρ hρ hρ1) (palmMeasure ρ hρ hρ1):=
  ⟨orderReroot_variable_measurable id _ measurable_id measurable_const,orderReroot_preservesPalm ρ hρ hρ1 k⟩
def orderRerootHilbert (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (k:ℤ):LineL2 ρ hρ hρ1→ₗᵢ[ℝ]LineL2 ρ hρ hρ1:=
  Lp.compMeasurePreservingₗᵢ ℝ _ (orderRerootMP ρ hρ hρ1 k)
theorem rankFlux_cylinderHilbertDivergence (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS0:0∉S) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace):
    lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L hL hZ)+
      (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS0 p hp L hL hZ F)-lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear false S hS0 p hp L hL hZ F))=
      actualRankFluxToLp ρ hρ hρ1 S p F-orderRerootHilbert ρ hρ hρ1 (-1) (actualRankFluxToLp ρ hρ hρ1 S p F):=by
  let V:=lineCylinderToLp ρ hρ hρ1
  let T:=orderRerootHilbert ρ hρ hρ1 (-1)
  let J:=actualRankFluxToLp ρ hρ hρ1 S p F
  let b:=V (rankDriftCylinderVector S hS0 p hp L hL hZ)
  let M:=V (lineGeneratorLinear true S hS0 p hp L hL hZ F)
  let U:=V (lineGeneratorLinear false S hS0 p hp L hL hZ F)
  change b+(M-U)=J-T J
  have hP:((T J):_→ℝ)=ᵐ[palmMeasure ρ hρ hρ1](fun η=>J (orderReroot η (-1))):=Lp.coeFn_compMeasurePreserving J (orderRerootMP ρ hρ hρ1 (-1))
  have hJ:(J:_→ℝ)=ᵐ[palmMeasure ρ hρ hρ1]actualRankFlux S p F.1:=MemLp.coeFn_toLp (actualRankFlux_memLp ρ hρ hρ1 S p F)
  have hR: (fun η=>J (orderReroot η (-1)))=ᵐ[palmMeasure ρ hρ hρ1](fun η=>actualRankFlux S p F.1 (orderReroot η (-1))):=
    hJ.comp_tendsto (orderRerootMP ρ hρ hρ1 (-1)).quasiMeasurePreserving.tendsto_ae
  apply Lp.ext
  filter_upwards [Lp.coeFn_add b (M-U),Lp.coeFn_sub M U,Lp.coeFn_sub J (T J),hP,hJ,hR,
    MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L hL hZ)),
    MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 (lineGeneratorLinear true S hS0 p hp L hL hZ F)),
    MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 (lineGeneratorLinear false S hS0 p hp L hL hZ F)),
    ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η h1 h2 h3 h4 h5 h6 h7 h8 h9 hr hl
  rw [h1,h3]
  change b η+(M-U) η=J η-(T J) η
  rw [h2]
  change b η+(M η-U η)=J η-(T J) η
  rw [h4,h5,h6]
  change b η+(M η-U η)=_
  change b η=_ at h7
  change M η=_ at h8
  change U η=_ at h9
  rw [h7,h8,h9]
  exact actualRankFlux_identity S p hS0 L (physicalCylinderRadius F) (physicalCylinderRadius_spec F).1 hZ η ⟨hr,hl⟩ F.1
#print axioms rankFlux_cylinderHilbertDivergence
end
end ASEP1D
