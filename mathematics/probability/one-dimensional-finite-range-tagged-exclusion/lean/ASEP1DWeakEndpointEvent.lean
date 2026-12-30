import ASEP1DGradientSumWeakPullback
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem weakL2_eventLimit {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    (U:ℕ→Lp ℝ 2 μ) (u:Lp ℝ 2 μ) (hU:∀v,Tendsto (fun n=>inner ℝ v (U n)) atTop (𝓝 (inner ℝ v u)))
    (A:Set α) (hA:MeasurableSet A):
    Tendsto (fun n=>∫a in A,U n a∂μ) atTop (𝓝 (∫a in A,u a∂μ)):=by
  let f:=A.indicator (fun _:α=>(1:ℝ))
  have hf:Measurable f:=measurable_const.indicator hA
  have hB:∀a,|f a|≤1:=by intro a;by_cases h:a∈A <;> simp [f,Set.indicator_of_mem,Set.indicator_of_notMem,h]
  have E:=weakL2_boundedTest μ U u hU f hf 1 hB
  have he(v:Lp ℝ 2 μ):(∫a,f a*v a∂μ)=∫a in A,v a∂μ:=by
    rw [←integral_indicator hA]
    apply integral_congr_ae
    exact Eventually.of_forall fun a=>by by_cases h:a∈A <;> simp [f,Set.indicator_of_mem,Set.indicator_of_notMem,h]
  simpa only [he] using E
theorem orientedGradientSum_pullback_integrable {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (g:α→(ℤ→Bool)) (hg:MeasurePreserving g μ (palmMeasure ρ hρ hρ1))
    (d:Lp ℝ 1 (palmMeasure ρ hρ hρ1)) (j:ℤ):
    Integrable (fun a=>orientedGradientSum (fun i=>d (orderReroot (g a) i)) j) μ:=by
  have hI(i:ℤ):Integrable (fun a=>d (orderReroot (g a) i)) μ:=((Lp.memLp d).comp_measurePreserving ((orderRerootMP ρ hρ hρ1 i).comp hg)).integrable (by norm_num)
  unfold orientedGradientSum
  by_cases hj:0≤j
  · simp only [if_pos hj]
    exact integrable_finset_sum _ fun i hi=>hI i
  · simp only [if_neg hj]
    exact (integrable_finset_sum (Finset.range (-j).toNat) fun i hi=>hI (-(i:ℤ)-1)).neg
theorem lineObservedPullback_ae (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal) (u:LineL2 ρ hρ hρ1):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,lineObservedPullback m S hS ρ hρ hρ1 p hp hpos t u a=u (lineObserved m S a t):=
  Lp.coeFn_compMeasurePreserving u (lineObservedMP m S hS ρ hρ hρ1 p hp hpos t)
theorem markedAmbient_rerootAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,
    orderReroot (lineObserved false S a t) (actualRankIntegerAdapted S t a)=lineObserved true S a t:=by
  filter_upwards [actualEnvInfiniteAllTime S hS ρ hρ hρ1 p hp] with a ha
  intro t
  change orderReroot (orderReroot (envAt S a t) (-actualRankIntegerAdapted S t a)) (actualRankIntegerAdapted S t a)=envAt S a t
  rw [orderReroot_comp _ (ha t),neg_add_cancel,orderReroot_zero]
theorem markedAmbient_initialAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,lineObserved false S a 0=lineObserved true S a 0:=by
  filter_upwards [actualRankIntegerAdapted_exactAllAE S hS ρ hρ hρ1 p hp,actualOrderRank_initial S ρ hρ hρ1 p hp] with a ha h0
  change orderReroot (envAt S a 0) (-actualRankIntegerAdapted S 0 a)=envAt S a 0
  rw [ha 0,h0,neg_zero,orderReroot_zero]
#print axioms weakL2_eventLimit
#print axioms orientedGradientSum_pullback_integrable
#print axioms lineObservedPullback_ae
#print axioms markedAmbient_rerootAE
#print axioms markedAmbient_initialAE
end
end ASEP1D
