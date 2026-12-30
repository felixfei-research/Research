import ASEP1DGapSpatialL1Max
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem gapDecodeMP (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    MeasurePreserving gapDecode (gapIntegerMeasure ρ hρ hρ1) (palmMeasure ρ hρ hρ1):=⟨gapDecode_measurable,gapDecode_pushforward ρ hρ hρ1⟩
theorem gapDecode_shift (g:ℤ→ℕ) (k:ℤ):
    gapDecode (gapShift k g)=orderReroot (gapDecode g) k:=by
  have hr:∀i:ℤ,∃x:ℤ,x ≥ i ∧ gapDecode g x=true:=(gapDecode_twoSided g).1
  have hl:∀i:ℤ,∃x:ℤ,x ≤ i ∧ gapDecode g x=true:=(gapDecode_twoSided g).2
  have E:gapSequence (orderReroot (gapDecode g) k)=gapShift k g:=by
    funext j
    rw [gapSequence_reroot _ _ _ hr hl,gapSequence_decode]
    rfl
  rw [←E,gapDecode_encode _ (orderReroot_unboundedRight _ _ hr hl) (orderReroot_unboundedLeft _ _ hr hl)]
theorem palmSpatialL1Max_scaledLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (d:Lp ℝ 1 (palmMeasure ρ hρ hρ1)) (hd:(∫η,d η∂palmMeasure ρ hρ hρ1)=0) (dir:Bool):
    Tendsto (fun N:ℕ=>(∫η,spatialMax (fun i η=>d (orderReroot η (gapShiftIndex dir i))) N η∂palmMeasure ρ hρ hρ1)/(N:ℝ)) atTop (𝓝 0):=by
  let μ:=palmMeasure ρ hρ hρ1
  let ν:=gapIntegerMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=palmMeasure_probability ρ hρ hρ1
  let P:=gapDecodeMP ρ hρ hρ1
  let u:=Lp.compMeasurePreservingₗᵢ ℝ gapDecode P d
  have hU: (u:_→ℝ)=ᵐ[ν] (fun g=>d (gapDecode g)):=Lp.coeFn_compMeasurePreserving d P
  have hu:(∫g,u g∂ν)=0:=by
    rw [integral_congr_ae hU,←integral_map gapDecode_measurable.aemeasurable (by rw [P.map_eq];exact (Lp.memLp d).aestronglyMeasurable),P.map_eq]
    exact hd
  have H:=gapSpatialL1Max_scaledLimit ρ hρ hρ1 u hu dir
  let X:=fun i η=>d (orderReroot η (gapShiftIndex dir i))
  let Y:=fun i g=>u (gapShift (gapShiftIndex dir i) g)
  have hXY:∀ᵐg∂ν,∀i,Y i g=X i (gapDecode g):=by
    rw [ae_all_iff]
    intro i
    have h:= (gapShiftMP ρ hρ hρ1 (gapShiftIndex dir i)).quasiMeasurePreserving.tendsto_ae.eventually hU
    filter_upwards [h] with g hg
    change u (gapShift (gapShiftIndex dir i) g)=_
    rw [hg,gapDecode_shift]
  have hX(i:ℕ):Integrable (X i) μ:=((Lp.memLp d).comp_measurePreserving (orderRerootMP ρ hρ hρ1 _)).integrable (by norm_num)
  have E(N:ℕ):(∫g,spatialMax Y N g∂ν)=∫η,spatialMax X N η∂μ:=by
    have he:∀ᵐg∂ν,spatialMax Y N g=spatialMax X N (gapDecode g):=by
      filter_upwards [hXY] with g hg
      unfold spatialMax spatialPartial
      simp_rw [hg]
    rw [integral_congr_ae he,←integral_map gapDecode_measurable.aemeasurable (by rw [P.map_eq];exact (spatialMax_integrable μ X hX N).aestronglyMeasurable),P.map_eq]
  change Tendsto (fun N:ℕ=>(∫η,spatialMax X N η∂μ)/(N:ℝ)) atTop (𝓝 0)
  change Tendsto (fun N:ℕ=>(∫g,spatialMax Y N g∂ν)/(N:ℝ)) atTop (𝓝 0) at H
  simpa only [E] using H
#print axioms gapDecodeMP
#print axioms gapDecode_shift
#print axioms palmSpatialL1Max_scaledLimit
end
end ASEP1D
