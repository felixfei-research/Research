import ASEP1DWeakEndpointMeanBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def palmPosMax (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (d:Lp ℝ 1 (palmMeasure ρ hρ hρ1)) (N:ℕ) (η:ℤ→Bool):ℝ:=
    spatialMax (fun i η=>d (orderReroot η (gapShiftIndex true i))) N η
theorem palmPosMax_integrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (d:Lp ℝ 1 (palmMeasure ρ hρ hρ1)) (N:ℕ):
    Integrable (palmPosMax ρ hρ hρ1 d N) (palmMeasure ρ hρ hρ1):=by
  exact spatialMax_integrable _ _ (fun i=>((Lp.memLp d).comp_measurePreserving (orderRerootMP ρ hρ hρ1 _)).integrable (by norm_num)) N
theorem palmPosMax_bounds (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (d:Lp ℝ 1 (palmMeasure ρ hρ hρ1)) (N j:ℕ) (hj:j≤N) (η:ℤ→Bool):
    |orientedGradientSum (fun i=>d (orderReroot η i)) (j:ℤ)|≤palmPosMax ρ hρ hρ1 d N η:=by
  unfold orientedGradientSum palmPosMax spatialMax
  rw [if_pos (Int.natCast_nonneg j),Int.toNat_natCast]
  exact Finset.le_sup' (f:=fun n=>|spatialPartial (fun i η=>d (orderReroot η (gapShiftIndex true i))) n η|) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))
theorem ambientEndpointMeanEstimate (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (T:NNReal) (d:Lp ℝ 1 (palmMeasure ρ hρ hρ1))
    (χ:ℤ→LinePathL2 S ρ hρ hρ1 p hp)
    (hχ:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀j:ℤ,χ j a-χ 0 a=
      orientedGradientSum (fun i=>d (orderReroot (lineObserved false S a T) i)) j-
      orientedGradientSum (fun i=>d (orderReroot (lineObserved false S a 0) i)) j)
    (N:ℕ):
    (∫a,|χ 0 a|∂pathLaw S ρ hρ hρ1 p hp)≤
      ‖(((N+1:ℕ):ℝ)⁻¹•∑j∈Finset.range (N+1),χ (j:ℤ))‖+
      2*(∫η,palmPosMax ρ hρ hρ1 d N η∂palmMeasure ρ hρ hρ1):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let f:=palmPosMax ρ hρ hρ1 d N
  let A:=fun a=>f (lineObserved false S a T)
  let B:=fun a=>f (lineObserved false S a 0)
  have hf:Integrable f (palmMeasure ρ hρ hρ1):=palmPosMax_integrable ρ hρ hρ1 d N
  have hA:Integrable A μ:=(((memLp_one_iff_integrable.mpr hf).comp_measurePreserving (lineObservedMP false S hS ρ hρ hρ1 p hp hpos T)).integrable (by norm_num))
  have hB:Integrable B μ:=(((memLp_one_iff_integrable.mpr hf).comp_measurePreserving (lineObservedMP false S hS ρ hρ hρ1 p hp hpos 0)).integrable (by norm_num))
  have hE:∀ᵐa∂μ,∀j:ℕ,j≤N→|χ (j:ℤ) a-χ 0 a|≤A a+B a:=by
    filter_upwards [hχ] with a H
    intro j hj
    rw [H]
    exact (abs_sub _ _).trans (add_le_add (palmPosMax_bounds ρ hρ hρ1 d N j hj _) (palmPosMax_bounds ρ hρ hρ1 d N j hj _))
  have H:=weakEndpointAverage_expected μ (fun j=>χ (j:ℤ)) A B (fun a=>spatialMax_nonneg _ _ _) (fun a=>spatialMax_nonneg _ _ _) hA hB N hE
  have E(t:NNReal):(∫a,f (lineObserved false S a t)∂μ)=∫η,f η∂palmMeasure ρ hρ hρ1:=by
    let P:=lineObservedMP false S hS ρ hρ hρ1 p hp hpos t
    rw [←integral_map P.measurable.aemeasurable (by rw [P.map_eq];exact hf.aestronglyMeasurable),P.map_eq]
  change _≤_+ (∫a,f (lineObserved false S a T)∂μ)+(∫a,f (lineObserved false S a 0)∂μ) at H
  rw [E T,E 0] at H
  exact H.trans (by linarith)
#print axioms palmPosMax_integrable
#print axioms palmPosMax_bounds
#print axioms ambientEndpointMeanEstimate
end
end ASEP1D
