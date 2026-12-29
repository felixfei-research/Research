import ASEPFiniteRangeActualFullDualUnique
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeActualEnergyTransportGraph (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D E:Finset Site) (hD:∀z∈D,z≠0) (hE:∀z∈E,z≠0)
    (p q:Site→ℝ) (hp:∀i,0≤p i) (hq:∀i,0≤q i) (hpos:0<∑i∈D,p i) (hqpos:0<∑i∈E,q i)
    (S:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos→L[ℂ]
      asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 E hE q hq hqpos)
    (hS:∀f,S (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos f)=
      asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 E hE q hq hqpos f)
    (a:(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure) (e:ASEPFiniteRangeArrowIndex E):
    (S (asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD p hp hpos a)).1 e=
      asepFiniteRangeArrowGradientCoeff ρ E q a.1.1 e:=by
  let V:=asepFiniteRangeCylinderGraph ρ D p
  let G:=asepFiniteRangeArrowGradientGraphCLM ρ hρ hρ1 D hD p hp hpos
  let T:=G.codRestrict (asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos)
    (fun a=>asepFiniteRangeTrueEnergyHilbertMem ρ hρ hρ1 D hD p hp hpos a.1 a.2)
  have hcl:a.1∈closure (V:Set _):=a.2
  have hApprox:∀n:ℕ,∃q∈V,dist a.1 q<((n:ℝ)+1)⁻¹:=fun n=>Metric.mem_closure_iff.mp hcl _ (inv_pos.mpr (by positivity))
  choose v hv hdist using hApprox
  have hinv:Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hvT:Tendsto v atTop (𝓝 a.1):=by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h:=hinv (Iio_mem_nhds hε)
    filter_upwards [h] with n hn
    exact (dist_comm a.1 (v n) ▸ hdist n).trans hn
  let U(n:ℕ):V.topologicalClosure:=⟨v n,V.le_topologicalClosure (hv n)⟩
  have hUT:Tendsto U atTop (𝓝 a):=tendsto_subtype_rng.mpr hvT
  have hL:Tendsto (fun n=>(S (T (U n))).1 e) atTop (𝓝 ((S (T a)).1 e)):=
    (((seqEvalCLM _ e).continuous.comp (continuous_subtype_val.comp (S.continuous.comp T.continuous))).tendsto a).comp hUT
  have hR:Tendsto (fun n=>asepFiniteRangeArrowGradientCoeff ρ E q (v n).1 e) atTop (𝓝 (asepFiniteRangeArrowGradientCoeff ρ E q a.1.1 e)):=
    (((asepFiniteRangeArrowGradientCoeffContinuous ρ E q e).comp continuous_fst).tendsto a.1).comp hvT
  have he:∀n,(S (T (U n))).1 e=asepFiniteRangeArrowGradientCoeff ρ E q (v n).1 e:=by
    intro n
    obtain ⟨f,hf⟩:=asepFiniteRangeCommonCylinderGraphLiftOntoCore ρ hρ hρ1 D hD p hp hpos (v n) (hv n)
    have h1:f.1=(v n).1:=by rw [←hf,asepFiniteRangeCommonCylinderGraphLiftFirst]
    have h2:asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos f=U n:=Subtype.ext hf
    rw [←h2]
    change (S (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos f)).1 e=_
    rw [hS]
    change asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 E hE q hq hqpos f e=_
    rw [asepFiniteRangeCommonCylinderGradientCoeffs,h1]
  exact tendsto_nhds_unique (hL.congr' (Eventually.of_forall he)) hR

#print axioms asepFiniteRangeActualEnergyTransportGraph
end
end ASEPTwoPin
