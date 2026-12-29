import ASEPFiniteRangeFiniteDegreeSectorDifference
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeBoundedDegreeDualSeqStrong (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (m:ℕ) (f:ℕ→GlobalCloudL2) (hf:∀n,actualDegreeAtMost m (f n))
    (b:ℕ→ASEPFiniteRangeArrowL2 D) (v:ASEPFiniteRangeArrowL2 D) (hb:Tendsto b atTop (𝓝 v))
    (hpair:∀n,∀g:asepFiniteRangeCommonCylinderCore,inner ℂ (f n) g.1=
      inner ℂ (b n) (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g)):
    ∃u:GlobalCloudL2,Tendsto f atTop (𝓝 u)∧actualDegreeAtMost m u∧
      ∀g:asepFiniteRangeCommonCylinderCore,inner ℂ u g.1=
        inner ℂ v (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g):=by
  let C:=Real.sqrt (2*(26*((m+1:ℕ):ℝ)*(∑j∈D,|p j|)))
  have hdiff(n l:ℕ):‖f n-f l‖≤C*‖b n-b l‖:=by
    refine asepFiniteRangeBoundedDegreeDualToL2 ρ hρ hρ1 D hD p hp hpos m (f n-f l) ?_ (b n-b l) ?_
    · intro B hB
      change f n B-f l B=0
      rw [hf n B hB,hf l B hB,sub_self]
    · intro g
      rw [inner_sub_left,inner_sub_left,hpair,hpair]
  have hc:CauchySeq f:=by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hb.cauchySeq (ε/(C+1)) (by positivity)
    refine ⟨N,?_⟩
    intro n hn l hl
    rw [dist_eq_norm]
    apply (hdiff n l).trans_lt
    have H:=hN n hn l hl
    rw [dist_eq_norm] at H
    have hC:0≤C:=Real.sqrt_nonneg _
    have hC':0<C+1:=by linarith
    calc
      _≤(C+1)*‖b n-b l‖:=by gcongr;linarith
      _<(C+1)*(ε/(C+1)):=mul_lt_mul_of_pos_left H hC'
      _=ε:=by field_simp
  obtain ⟨u,hu⟩:=cauchySeq_tendsto_of_complete hc
  refine ⟨u,hu,?_,?_⟩
  · rw [←actualPalmDegreeAtMostSubmoduleMem]
    exact (actualPalmDegreeAtMostSubmoduleClosed m).mem_of_tendsto hu (Eventually.of_forall fun n=>(actualPalmDegreeAtMostSubmoduleMem m _).2 (hf n))
  · intro g
    have H1:=hu.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=g.1))
    have H2:=hb.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g))
    exact tendsto_nhds_unique (H1.congr' (Eventually.of_forall fun n=>hpair n g)) H2

#print axioms asepFiniteRangeBoundedDegreeDualSeqStrong
end
end ASEPTwoPin
