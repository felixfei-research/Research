import ASEP1DRankCorrectedEndpointMesh
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem actualRankCorrectedEndpointMesh_integral_difference (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (F:LineCylinderSpace) (s t:NNReal) (hst:s<t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))):
    Tendsto (fun n=>(∫a in B,actualRankCorrectedEndpointMesh S F s t n a∂pathLaw S ρ hρ hρ1 p hp)-
      (∫a in B,actualRankCorrectedMesh S F s t n a∂pathLaw S ρ hρ hρ1 p hp)) atTop (𝓝 0):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let E:=actualRankCorrectedEndpointMesh S F s t
  let A:=actualRankCorrectedMesh S F s t
  let U:=actualRankEndpointSquareMesh S s t
  let V:=actualRankSquareMeshSum S s t
  let W:=actualRankCorrectedCrossError S p (F.1 ∘ lineConfig) s t
  have hEI:∀n,Integrable (E n) μ:=actualRankCorrectedEndpointMesh_integrable S hS ρ hρ hρ1 p hp hpos F s t
  have hAI:∀n,Integrable (A n) μ:=by
    intro n;unfold A actualRankCorrectedMesh
    exact integrable_finset_sum _ (fun i _=>actualRankCorrectedStep_square_integrable S ρ hρ hρ1 p hp F _ _)
  have hUI:∀n,Integrable (U n) μ:=actualRankEndpointSquareMesh_integrable S hS ρ hρ hρ1 p hp hpos s t
  have hVI:∀n,Integrable (V n) μ:=actualRankSquareMeshSum_integrable S ρ hρ hρ1 p hp s t
  have hU:=actualRankEndpointSquareMesh_integral_limit S hS ρ hρ hρ1 p hp hpos s t hst B
  have hV:=actualRankStepSquareMesh_integral_limit S hS ρ hρ hρ1 p hp hpos s t hst B
  have hUV:Tendsto (fun n=>(∫a in B,U n a∂μ)-(∫a in B,V n a∂μ)) atTop (𝓝 0):=by simpa only [sub_self] using hU.sub hV
  obtain ⟨C,hC⟩:=F.2.2.1
  have hW:=actualRankCorrectedCrossError_L1 S hS ρ hρ hρ1 p hp hpos (F.1 ∘ lineConfig) C (fun η=>hC (lineConfig η)) s t hst
  have hW0:Tendsto (fun n=>(eLpNorm (W n) 1 μ).toReal) atTop (𝓝 0):=by
    have H:=(ENNReal.tendsto_toReal (a:=0) (by norm_num)).comp hW
    simpa only [Function.comp_apply,ENNReal.toReal_zero] using H
  have hWI:∀ᶠn in atTop,Integrable (W n) μ:=by
    filter_upwards [rankMeshValid_eventually S p hpos s t hst.le] with n hn
    have he:W n=(E n-A n)-(U n-V n):=by
      funext a
      change W n a=(E n a-A n a)-(U n a-V n a)
      have H:=actualRankCorrectedEndpointMesh_crossIdentity S p F s t n hn a
      change E n a-A n a=U n a-V n a+W n a at H
      linarith
    rw [he]
    exact ((hEI n).sub (hAI n)).sub ((hUI n).sub (hVI n))
  have hWT:Tendsto (fun n=>∫a in B,W n a∂μ) atTop (𝓝 0):=by
    rw [Metric.tendsto_nhds] at hW0 ⊢
    intro ε hε
    filter_upwards [hWI,hW0 ε hε] with n hnI hn
    rw [Real.dist_eq,sub_zero] at hn ⊢
    have H:=integral_set_difference_le_L1 μ (W n) (fun _=>0) hnI (integrable_zero _ _ _) B
    simp only [integral_zero,sub_zero] at H
    have hEq:(W n-(fun _=>0))=W n:=by funext a;simp
    rw [hEq] at H
    exact H.trans_lt ((le_abs_self _).trans_lt hn)
  have hLim:Tendsto (fun n=>(∫a in B,U n a∂μ)-(∫a in B,V n a∂μ)+(∫a in B,W n a∂μ)) atTop (𝓝 0):=by simpa only [add_zero] using hUV.add hWT
  apply hLim.congr'
  filter_upwards [rankMeshValid_eventually S p hpos s t hst.le,hWI] with n hn hWi
  have he:(E n-A n)=(U n-V n)+W n:=funext fun a=>actualRankCorrectedEndpointMesh_crossIdentity S p F s t n hn a
  have H:=congrArg (fun f:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ=>∫a in B,f a∂μ) he
  change (∫a in B,E n a-A n a∂μ)=(∫a in B,U n a-V n a+W n a∂μ) at H
  have hUVint:Integrable (fun a=>U n a-V n a) μ:=(hUI n).sub (hVI n)
  rw [integral_sub (hEI n).integrableOn (hAI n).integrableOn,integral_add hUVint.integrableOn hWi.integrableOn,integral_sub (hUI n).integrableOn (hVI n).integrableOn] at H
  exact H.symm
#print axioms actualRankCorrectedEndpointMesh_integral_difference
end
end ASEP1D
