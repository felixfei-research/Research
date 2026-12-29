import ASEPFiniteRangeMarkedEnvironmentModification
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedJointRegularization (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal):(ASEPFiniteRangeMarkedState D):=
  (asepFiniteRangeMarkedEnvRegularization D a t,asepFiniteRangeMarkedCountRegularization D a t)

theorem asepFiniteRangeMarkedJointRegularizationMeasurable (D:Finset Site) (t:NNReal):
    Measurable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>asepFiniteRangeMarkedJointRegularization D a t):=
  (asepFiniteRangeMarkedEnvRegularizationMeasurable D t).prodMk (asepFiniteRangeMarkedCountRegularizationMeasurable D t)

theorem asepFiniteRangeMarkedJointModification (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:NNReal):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,asepFiniteRangeMarkedJointRegularization D a t=asepFiniteRangeMarkedPathState D a t:=by
  filter_upwards [asepFiniteRangeMarkedEnvModification D ρ hρ hρ1 p hp t,asepFiniteRangeMarkedCountRegularizationModification D ρ hρ hρ1 p hp t] with a h1 h2
  exact Prod.ext h1 h2

theorem asepFiniteRangeMarkedJointGridLaw (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (S:Finset NNReal) (hS:S.Nonempty):
    Measure.map (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun i=>asepFiniteRangeMarkedJointRegularization D a (actualPalmMarkedTimeGrid S hS i))
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=asepFiniteRangeMarkedTimeSetLaw D ρ hρ hρ1 p hp S hS:=by
  rw [←asepFiniteRangeMarkedRealTimeDecodedGridLaw]
  apply Measure.map_congr
  have H:∀ᵐ a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀i:Fin (actualPalmMarkedTimeSize S+1),
      asepFiniteRangeMarkedJointRegularization D a (actualPalmMarkedTimeGrid S hS i)=asepFiniteRangeMarkedPathState D a (actualPalmMarkedTimeGrid S hS i):=by
    rw [ae_all_iff]
    exact fun i=>asepFiniteRangeMarkedJointModification D ρ hρ hρ1 p hp _
  filter_upwards [H] with a ha
  funext i;exact ha i

theorem asepFiniteRangeMarkedCountRealRightContinuous (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:ℝ) (ht:0≤t):
    Tendsto (fun v:ℝ=>asepFiniteRangeMarkedCountRegularization D a v.toNNReal) (𝓝[≥] t)
      (𝓝 (asepFiniteRangeMarkedCountRegularization D a t.toNNReal)):=by
  obtain ⟨u,hu,h⟩:=asepFiniteRangeMarkedCountRegularizationRightConstant D a t.toNNReal
  have hu':t<(u:ℝ):=by
    have H:(t.toNNReal:ℝ)<(u:ℝ):=by exact_mod_cast hu
    rwa [Real.coe_toNNReal _ ht] at H
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu')] with v hv hv'
  have hv0:0≤v:=ht.trans hv
  have hvu:v.toNNReal<u:=by
    apply NNReal.coe_lt_coe.mp
    rwa [Real.coe_toNNReal _ hv0]
  exact (h v.toNNReal (Real.toNNReal_mono hv) hvu).symm

theorem asepFiniteRangeMarkedCountRealLeftLimit (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:ℝ) (ht:0<t):
    ∃c:(ASEPFiniteRangeCountRegister D),Tendsto (fun v:ℝ=>asepFiniteRangeMarkedCountRegularization D a v.toNNReal) (𝓝[<] t) (𝓝 c):=by
  have ht':0<t.toNNReal:=by exact_mod_cast (show (0:ℝ)<(t.toNNReal:ℝ) by rwa [Real.coe_toNNReal _ ht.le])
  obtain ⟨u,hu,c,h⟩:=asepFiniteRangeMarkedCountRegularizationLeftConstant D a t.toNNReal ht'
  have hu':(u:ℝ)<t:=by
    have H:(u:ℝ)<(t.toNNReal:ℝ):=by exact_mod_cast hu
    rwa [Real.coe_toNNReal _ ht.le] at H
  refine ⟨c,?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu')] with v hv hv'
  have hv0:0≤v:=u.2.trans hv'.le
  have huv:u<v.toNNReal:=by apply NNReal.coe_lt_coe.mp; rwa [Real.coe_toNNReal _ hv0]
  have hvt:v.toNNReal<t.toNNReal:=by apply NNReal.coe_lt_coe.mp; rwa [Real.coe_toNNReal _ hv0,Real.coe_toNNReal _ ht.le]
  exact (h v.toNNReal huv hvt).symm

theorem asepFiniteRangeMarkedJointAERealCadlag (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
:
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      (∀t:ℝ,0≤t→
        Tendsto (fun v=>(fun x:Site=>actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) v x,
          asepFiniteRangeMarkedCountRegularization D a v.toNNReal)) (𝓝[≥] t)
          (𝓝 (asepFiniteRangeMarkedJointRegularization D a t.toNNReal)))∧
      (∀t:ℝ,0<t→∃L:(ASEPFiniteRangeMarkedState D),
        Tendsto (fun v=>(fun x:Site=>actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) v x,
          asepFiniteRangeMarkedCountRegularization D a v.toNNReal)) (𝓝[<] t) (𝓝 L)):=by
  filter_upwards [asepFiniteRangeMarkedEnvRegularizationAERealCadlag D ρ hρ hρ1 p hp] with a ha
  constructor
  · intro t ht
    have h:=(ha t).1.prodMk_nhds (asepFiniteRangeMarkedCountRealRightContinuous D a t ht)
    change Tendsto _ (𝓝[≥] t) (𝓝 (fun x:Site=>actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) (t.toNNReal:ℝ) x,asepFiniteRangeMarkedCountRegularization D a t.toNNReal))
    rw [Real.coe_toNNReal _ ht]
    exact h
  · intro t ht
    obtain ⟨L,hL⟩:=(ha t).2
    obtain ⟨c,hc⟩:=asepFiniteRangeMarkedCountRealLeftLimit D a t ht
    exact ⟨(L,c),hL.prodMk_nhds hc⟩

#print axioms asepFiniteRangeMarkedJointRegularizationMeasurable
#print axioms asepFiniteRangeMarkedJointModification
#print axioms asepFiniteRangeMarkedJointGridLaw
#print axioms asepFiniteRangeMarkedCountRealRightContinuous
#print axioms asepFiniteRangeMarkedCountRealLeftLimit
#print axioms asepFiniteRangeMarkedJointAERealCadlag
end
end ASEPTwoPin
