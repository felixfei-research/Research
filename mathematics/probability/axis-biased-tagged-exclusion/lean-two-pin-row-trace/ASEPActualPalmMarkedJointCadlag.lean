import ASEPActualPalmMarkedEnvironmentModification
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedJointRegularization (a:ActualPalmMarkedRealTimePath) (t:NNReal):ActualPalmMarkedState:=
  (actualPalmMarkedEnvRegularization a t,actualPalmMarkedCountRegularization a t)

theorem actualPalmMarkedJointRegularizationMeasurable (t:NNReal):
    Measurable (fun a:ActualPalmMarkedRealTimePath=>actualPalmMarkedJointRegularization a t):=
  (actualPalmMarkedEnvRegularizationMeasurable t).prodMk (actualPalmMarkedCountRegularizationMeasurable t)

theorem actualPalmMarkedJointModification (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (t:NNReal):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,actualPalmMarkedJointRegularization a t=actualPalmMarkedPathState a t:=by
  filter_upwards [actualPalmMarkedEnvModification ρ hρ hρ1 p hp hpos t,actualPalmMarkedCountRegularizationModification ρ hρ hρ1 p hp t] with a h1 h2
  exact Prod.ext h1 h2

theorem actualPalmMarkedJointGridLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (S:Finset NNReal) (hS:S.Nonempty):
    Measure.map (fun a:ActualPalmMarkedRealTimePath=>fun i=>actualPalmMarkedJointRegularization a (actualPalmMarkedTimeGrid S hS i))
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=actualPalmMarkedTimeSetLaw ρ hρ hρ1 p hp S hS:=by
  rw [←actualPalmMarkedRealTimeDecodedGridLaw]
  apply Measure.map_congr
  have H:∀ᵐ a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀i:Fin (actualPalmMarkedTimeSize S+1),
      actualPalmMarkedJointRegularization a (actualPalmMarkedTimeGrid S hS i)=actualPalmMarkedPathState a (actualPalmMarkedTimeGrid S hS i):=by
    rw [ae_all_iff]
    exact fun i=>actualPalmMarkedJointModification ρ hρ hρ1 p hp hpos _
  filter_upwards [H] with a ha
  funext i;exact ha i

theorem actualPalmMarkedCountRealRightContinuous (a:ActualPalmMarkedRealTimePath) (t:ℝ) (ht:0≤t):
    Tendsto (fun v:ℝ=>actualPalmMarkedCountRegularization a v.toNNReal) (𝓝[≥] t)
      (𝓝 (actualPalmMarkedCountRegularization a t.toNNReal)):=by
  obtain ⟨u,hu,h⟩:=actualPalmMarkedCountRegularizationRightConstant a t.toNNReal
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

theorem actualPalmMarkedCountRealLeftLimit (a:ActualPalmMarkedRealTimePath) (t:ℝ) (ht:0<t):
    ∃c:ActualPalmCountRegister,Tendsto (fun v:ℝ=>actualPalmMarkedCountRegularization a v.toNNReal) (𝓝[<] t) (𝓝 c):=by
  have ht':0<t.toNNReal:=by exact_mod_cast (show (0:ℝ)<(t.toNNReal:ℝ) by rwa [Real.coe_toNNReal _ ht.le])
  obtain ⟨u,hu,c,h⟩:=actualPalmMarkedCountRegularizationLeftConstant a t.toNNReal ht'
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

theorem actualPalmMarkedJointAERealCadlag (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      (∀t:ℝ,0≤t→
        Tendsto (fun v=>(fun x:Site=>actualPalmRightValue (actualPalmMarkedClampedEnv a) v x,
          actualPalmMarkedCountRegularization a v.toNNReal)) (𝓝[≥] t)
          (𝓝 (actualPalmMarkedJointRegularization a t.toNNReal)))∧
      (∀t:ℝ,0<t→∃L:ActualPalmMarkedState,
        Tendsto (fun v=>(fun x:Site=>actualPalmRightValue (actualPalmMarkedClampedEnv a) v x,
          actualPalmMarkedCountRegularization a v.toNNReal)) (𝓝[<] t) (𝓝 L)):=by
  filter_upwards [actualPalmMarkedEnvRegularizationAERealCadlag ρ hρ hρ1 p hp hpos] with a ha
  constructor
  · intro t ht
    have h:=(ha t).1.prodMk_nhds (actualPalmMarkedCountRealRightContinuous a t ht)
    change Tendsto _ (𝓝[≥] t) (𝓝 (fun x:Site=>actualPalmRightValue (actualPalmMarkedClampedEnv a) (t.toNNReal:ℝ) x,actualPalmMarkedCountRegularization a t.toNNReal))
    rw [Real.coe_toNNReal _ ht]
    exact h
  · intro t ht
    obtain ⟨L,hL⟩:=(ha t).2
    obtain ⟨c,hc⟩:=actualPalmMarkedCountRealLeftLimit a t ht
    exact ⟨(L,c),hL.prodMk_nhds hc⟩

#print axioms actualPalmMarkedJointRegularizationMeasurable
#print axioms actualPalmMarkedJointModification
#print axioms actualPalmMarkedJointGridLaw
#print axioms actualPalmMarkedCountRealRightContinuous
#print axioms actualPalmMarkedCountRealLeftLimit
#print axioms actualPalmMarkedJointAERealCadlag
end
end ASEPTwoPin
