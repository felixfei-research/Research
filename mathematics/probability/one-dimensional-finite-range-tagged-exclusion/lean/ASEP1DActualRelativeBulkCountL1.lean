import ASEP1DActualRelativeBulkCount
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRelativeBulkValidMeshSum_eventuallyExact (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (b w:ℤ) (s t:NNReal) (hst:s≤t):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,∀ᶠn:ℕ in atTop,
      relativeBulkValidMeshSum S p b w s t n a=actualRelativeBulkCount S b w a s t:=by
  filter_upwards [actualRelativeBulkCount_mesh_eventuallyExact S ρ hρ hρ1 p hp b w s t hst] with a ha
  filter_upwards [ha,rankMeshValid_eventually S p hpos s t hst] with n hn hsmall
  rw [relativeBulkValidMeshSum,if_pos hsmall]
  exact hn
theorem actualRelativeBulkCount_meshL1 (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (b w:ℤ) (hb:b≠0) (hw:w∈S) (s t:NNReal) (hst:s<t):
    MemLp (fun a=>actualRelativeBulkCount S b w a s t) 2 (pathLaw S ρ hρ hρ1 p hp)∧
      Tendsto (fun n=>eLpNorm (relativeBulkMeshSum S b w s t n-(fun a=>actualRelativeBulkCount S b w a s t)) 1 (pathLaw S ρ hρ hρ1 p hp)) atTop (𝓝 0):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let C:=relativeBulkMeshUniformMoment S p b w s t
  have hC:0≤C:=mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst.le))
    (add_nonneg (hp w) (mul_nonneg (relativeBulkTaylorConstant_nonneg S p b w) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst.le))))
  have H:=uniformSquare_eventuallyL1 (pathLaw S ρ hρ hρ1 p hp) (relativeBulkValidMeshSum S p b w s t)
    (fun a=>actualRelativeBulkCount S b w a s t)
    (relativeBulkValidMeshSum_measurable S p b w s t) (relativeBulkValidMeshSum_sq_integrable S ρ hρ hρ1 p hp b w s t)
    (C+C^2) (add_nonneg hC (sq_nonneg _)) (relativeBulkValidMeshSum_uniformSquare S hS ρ hρ hρ1 p hp hpos b w hb hw s t hst)
    (actualRelativeBulkValidMeshSum_eventuallyExact S ρ hρ hρ1 p hp hpos b w s t hst.le)
  refine ⟨H.1,H.2.congr' ?_⟩
  filter_upwards [rankMeshValid_eventually S p hpos s t hst.le] with n hn
  have he:relativeBulkValidMeshSum S p b w s t n=relativeBulkMeshSum S b w s t n:=funext fun a=>by rw [relativeBulkValidMeshSum,if_pos hn]
  rw [he]
#print axioms actualRelativeBulkValidMeshSum_eventuallyExact
#print axioms actualRelativeBulkCount_meshL1
end
end ASEP1D
