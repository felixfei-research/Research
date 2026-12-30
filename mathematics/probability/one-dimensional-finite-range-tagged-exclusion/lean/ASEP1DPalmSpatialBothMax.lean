import ASEP1DActualRankDiffusiveMoment
import ASEP1DActualWeakRankEndpointIdentity
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def palmBothMax (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (d:Lp ℝ 1 (palmMeasure ρ hρ hρ1)) (N:ℕ) (η:ℤ→Bool):ℝ:=
    ∑dir:Bool,spatialMax (fun i η=>d (orderReroot η (gapShiftIndex dir i))) N η
theorem palmBothMax_nonneg (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (d:Lp ℝ 1 (palmMeasure ρ hρ hρ1)) (N:ℕ) (η:ℤ→Bool):
    0≤palmBothMax ρ hρ hρ1 d N η:=Finset.sum_nonneg (fun i hi=>spatialMax_nonneg _ _ _)
theorem palmBothMax_integrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (d:Lp ℝ 1 (palmMeasure ρ hρ hρ1)) (N:ℕ):
    Integrable (palmBothMax ρ hρ hρ1 d N) (palmMeasure ρ hρ hρ1):=by
  exact integrable_finset_sum _ (fun dir hi=>spatialMax_integrable _ _ (fun i=>((Lp.memLp d).comp_measurePreserving (orderRerootMP ρ hρ hρ1 _)).integrable (by norm_num)) N)
theorem palmBothMax_bounds (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (d:Lp ℝ 1 (palmMeasure ρ hρ hρ1)) (N:ℕ) (j:ℤ) (hj:|j|≤(N:ℤ)) (η:ℤ→Bool):
    |orientedGradientSum (fun i=>d (orderReroot η i)) j|≤palmBothMax ρ hρ hρ1 d N η:=by
  have hDir(dir:Bool):spatialMax (fun i η=>d (orderReroot η (gapShiftIndex dir i))) N η≤palmBothMax ρ hρ hρ1 d N η:=
    Finset.single_le_sum (f:=fun dir=>spatialMax (fun i η=>d (orderReroot η (gapShiftIndex dir i))) N η) (fun _ _=>spatialMax_nonneg _ _ _) (Finset.mem_univ dir)
  unfold orientedGradientSum
  split_ifs with h
  · refine (Finset.le_sup' (f:=fun n=>|spatialPartial (fun i η=>d (orderReroot η (gapShiftIndex true i))) n η|) ?_).trans (hDir true)
    apply Finset.mem_range.mpr
    rw [abs_of_nonneg h] at hj
    omega
  · rw [abs_neg]
    refine (Finset.le_sup' (f:=fun n=>|spatialPartial (fun i η=>d (orderReroot η (gapShiftIndex false i))) n η|) ?_).trans (hDir false)
    apply Finset.mem_range.mpr
    rw [abs_of_nonpos (by omega)] at hj
    omega
theorem palmBothMax_scaledLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (d:Lp ℝ 1 (palmMeasure ρ hρ hρ1))
    (hd:(∫η,d η∂palmMeasure ρ hρ hρ1)=0):
    Tendsto (fun N:ℕ=>(∫η,palmBothMax ρ hρ hρ1 d N η∂palmMeasure ρ hρ hρ1)/(N:ℝ)) atTop (𝓝 0):=by
  let μ:=palmMeasure ρ hρ hρ1
  have H(dir:Bool):=palmSpatialL1Max_scaledLimit ρ hρ hρ1 d hd dir
  have E(N:ℕ):(∫η,palmBothMax ρ hρ hρ1 d N η∂μ)/(N:ℝ)=
      (∑dir:Bool,(∫η,spatialMax (fun i η=>d (orderReroot η (gapShiftIndex dir i))) N η∂μ)/(N:ℝ)):=by
    unfold palmBothMax
    have hI(dir:Bool):Integrable (fun η=>spatialMax (fun i η=>d (orderReroot η (gapShiftIndex dir i))) N η) μ:=spatialMax_integrable _ _ (fun i=>((Lp.memLp d).comp_measurePreserving (orderRerootMP ρ hρ hρ1 _)).integrable (by norm_num)) N
    rw [integral_finset_sum _ (fun dir hi=>hI dir),Finset.sum_div]
  change Tendsto (fun N:ℕ=>(∫η,palmBothMax ρ hρ hρ1 d N η∂μ)/(N:ℝ)) atTop (𝓝 0)
  simp_rw [E]
  have HH:=tendsto_finset_sum Finset.univ (fun dir hi=>H dir)
  simpa using HH
#print axioms palmBothMax_nonneg
#print axioms palmBothMax_integrable
#print axioms palmBothMax_bounds
#print axioms palmBothMax_scaledLimit
end
end ASEP1D
