import ASEPFiniteRangeCloudGraphEndpointLinear
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeCloudGraphEndpointUnitMaximal (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (N:ℕ) (ε:ℝ) (hε:0<ε):
    let r:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,asepFiniteRangeCylinderGeneratorLp ρ D p V g hg)
    let B:=‖actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g‖
    let X:=asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos q hq
    (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)
      {a|∃j:ℕ,j<N∧∃t:NNReal,(j:NNReal)≤t∧t≤(j:NNReal)+1∧ε+2*B < |X t a-X j a| }≤
      ENNReal.ofReal ((N:ℝ)*(32*actualPalmGraphEnergy (q-r)+4*‖q.2-r.2‖^2)/ε^2):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let r:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,asepFiniteRangeCylinderGeneratorLp ρ D p V g hg)
  let hr:=(asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg).2
  let B:=‖actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g‖
  let X:=asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos q hq
  let Y:=asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos r hr
  let d:=q-r
  let hd: d∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure:=Submodule.sub_mem _ hq hr
  let W:=asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos d hd
  let M:=asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos d hd
  let A:=asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 d.2
  let E1:={a|∃t:NNReal,t≤(N:NNReal)∧ε/4 < |M t a|}
  let E2:={a|∃j:ℕ,j<N∧∃t:NNReal,(j:NNReal)≤t∧t≤(j:NNReal)+1∧ε/2 < |A t a-A j a|}
  have hI:∀ᵐa ∂μ,a∈{a|∃j:ℕ,j<N∧∃t:NNReal,(j:NNReal)≤t∧t≤(j:NNReal)+1∧ε+2*B < |X t a-X j a| }→a∈E1∪E2:=by
    filter_upwards [asepFiniteRangeCloudGraphEndpointSubAE D hD ρ hρ hρ1 p hp hpos q r hq hr,
      asepFiniteRangeCloudGraphCylinderEndpointBoundAE D hD ρ hρ hρ1 p hp hpos V g hg] with a hsub hb ha
    obtain ⟨j,hj,t,hjt,htj,ha⟩:=ha
    by_contra hno
    have hjN:(j:NNReal)≤N:=by exact_mod_cast hj.le
    have htN:t≤(N:NNReal):=htj.trans (by exact_mod_cast Nat.succ_le_iff.mpr hj)
    have hMt:|M t a|≤ε/4:=le_of_not_gt (fun h=>hno (Or.inl ⟨t,htN,h⟩))
    have hMj:|M j a|≤ε/4:=le_of_not_gt (fun h=>hno (Or.inl ⟨j,hjN,h⟩))
    have hA:|A t a-A j a|≤ε/2:=le_of_not_gt (fun h=>hno (Or.inr ⟨j,hj,t,hjt,htj,h⟩))
    have hDt:W t a=X t a-Y t a:=hsub t
    have hDj:W j a=X j a-Y j a:=hsub j
    have hD:W t a-W j a=M t a-M j a+(A t a-A j a):=by unfold W asepFiniteRangeCloudGraphEndpoint M A;ring
    have hD':|W t a-W j a|≤ε:=by
      rw [hD]
      have H:=abs_sub_le (M t a) 0 (M j a)
      simp only [sub_zero,zero_sub,abs_neg] at H
      linarith [H,abs_add_le (M t a-M j a) (A t a-A j a)]
    have hY:|Y t a-Y j a|≤2*B:=by
      have H1:|Y t a|≤B:=hb t
      have H2:|Y j a|≤B:=hb j
      have H:=abs_sub_le (Y t a) 0 (Y j a)
      simp only [sub_zero,zero_sub,abs_neg] at H
      linarith [H]
    have he:X t a-X j a=(W t a-W j a)+(Y t a-Y j a):=by rw [hDt,hDj];ring
    rw [he] at ha
    linarith [abs_add_le (W t a-W j a) (Y t a-Y j a)]
  apply (measure_mono_ae hI).trans
  apply (measure_union_le E1 E2).trans
  have H1:=asepFiniteRangeCloudGraphMMaximal D hD ρ hρ hρ1 p hp hpos d hd N (ε/4) (by positivity)
  have H2:=asepFiniteRangeCloudUnitPrimitiveMaximal D hD ρ hρ hρ1 p hp hpos d.2 N (ε/2) (by positivity)
  apply (add_le_add H1 H2).trans_eq
  have hE:=neg_nonneg.mpr (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD p hp hpos d hd)
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  change 2*(N:ℝ)*actualPalmGraphEnergy d/(ε/4)^2+(N:ℝ)*‖d.2‖^2/(ε/2)^2=(N:ℝ)*(32*actualPalmGraphEnergy d+4*‖d.2‖^2)/ε^2
  ring

#print axioms asepFiniteRangeCloudGraphEndpointUnitMaximal
end
end ASEPTwoPin
