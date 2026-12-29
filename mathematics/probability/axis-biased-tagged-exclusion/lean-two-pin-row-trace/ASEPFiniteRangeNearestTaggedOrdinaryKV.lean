import ASEPFiniteRangeActualL2SourceRiesz
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeNearestTaggedOrdinaryKV (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (q:Fin 4→ℝ) (D:Finset Site)
    (hp:∀i,0≤p i) (hq:∀i,0≤q i) (hD:∀z∈D,z≠0) (hpos:0<∑i∈D,p i) (hqpos:0<∑i:Fin 4,q i)
    (hx:0<q 0+q 1) (hy:0<q 2+q 3)
    (hEq:(actualPalmCylinderGraph ρ q).topologicalClosure≤(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity q i≠0)
    (lam:ℕ→ℝ) (hlam:∀n,0<lam n) (h0:Tendsto lam atTop (𝓝 0)):
    ∃u:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos,
      Tendsto (fun n=>let a:=asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p hp hpos (lam n) (hlam n) (actualPalmTaggedDriftCloud ρ q k); (((Real.sqrt (lam n):ℂ) • a.1.1),asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD p hp hpos a)) atTop (𝓝 (0,u)):=by
  let f:=actualPalmTaggedDriftCloud ρ q k
  obtain ⟨w,hM0,hG0⟩:=actualPalmTaggedDriftFullKV ρ hρ hρ1 q hq hqpos hx hy k hv
  have hlamT:Tendsto lam atTop (nhdsWithin 0 (Ioi 0)):=tendsto_nhdsWithin_iff.mpr ⟨h0,Eventually.of_forall hlam⟩
  have hM:=hM0.comp hlamT
  have hG:=hG0.comp hlamT
  let a(n:ℕ):(actualPalmCylinderGraph ρ q).topologicalClosure:=
    ⟨actualPalmPhysicalResolventPair ρ hρ hρ1 q hq hqpos (lam n) (hlam n) f,
      (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 q hq hqpos (lam n) (hlam n) f).1⟩
  let A(n:ℕ):=(asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p hp hpos (lam n) (hlam n)) f
  have he:∀n,(a n).1=(A n).1:=by
    intro n
    let c:(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure:=⟨(a n).1,hEq (a n).2⟩
    have hc:actualPalmGraphResolventMap (lam n) c.1=f:=
      (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 q hq hqpos (lam n) (hlam n) f).2
    have hA:actualPalmGraphResolventMap (lam n) (A n).1=f:=
      asepFiniteRangeActualResolventLinearExact ρ hρ hρ1 D hD p hp hpos (lam n) (hlam n) f
    have h:= (actualPalmClosedDissipativeGraphResolventAntilipschitz (lam n) (hlam n) _
      (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD p hp hpos)).injective (hc.trans hA.symm)
    exact congrArg Subtype.val h
  have hC:CauchySeq (fun n=>actualPalmArrowGradientLinear ρ hρ hρ1 q hq hqpos (a n)):=
    by
      apply Tendsto.cauchySeq (x:=w)
      apply hG.congr
      intro n
      simp [Function.comp_def,actualPalmPhysicalResolventGraphAllMass,hlam n,a,f,actualPalmArrowGradientCLM]
  have hC':CauchySeq (fun n=>asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD p hp hpos (A n)):=
    asepFiniteRangeNearestArrowCauchy ρ hρ hρ1 p q D hp hq hD hpos hqpos a A he hC
  haveI:CompleteSpace (asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos):=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨u,hu⟩:=cauchySeq_tendsto_of_complete hC'
  refine ⟨u,?_⟩
  have hM':Tendsto (fun n=>((Real.sqrt (lam n):ℂ) • (A n).1.1:GlobalCloudL2)) atTop (𝓝 0):=by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h:=hM (Iio_mem_nhds (sq_pos_of_pos hε))
    filter_upwards [h] with n hn
    rw [dist_zero_right]
    apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    rw [actualPalmMassScaledNormSq (lam n) (hlam n).le,←he n]
    simpa [Function.comp_def,actualPalmPhysicalResolventGraphAllMass,hlam n,a,f] using hn
  exact hM'.prodMk_nhds hu

#print axioms asepFiniteRangeNearestTaggedOrdinaryKV
end
end ASEPTwoPin
