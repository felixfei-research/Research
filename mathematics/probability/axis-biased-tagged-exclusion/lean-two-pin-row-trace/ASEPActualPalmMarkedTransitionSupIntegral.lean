import ASEPActualPalmMarkedTruncateLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

theorem actualPalmCountBoxEventually (c:ActualPalmCountRegister):∀ᶠN:ℕ in atTop,c∈actualPalmCountBox N:=by
  refine eventually_atTop.mpr ⟨(∑i:Fin 4,c i)+1,fun N hN=>?_⟩
  rw [actualPalmCountBoxMem]
  intro i
  have h: c i≤∑j:Fin 4,c j:=Finset.single_le_sum (fun j _=>Nat.zero_le (c j)) (Finset.mem_univ i)
  omega

theorem actualPalmMarkedTransitionSupIntegral (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ActualPalmMarkedState) (F:actualPalmMarkedSupClosure):
    (∫z,F.1 z ∂actualPalmMarkedTransitionMeasure p hp t ht u)=
      (actualPalmMarkedInfiniteSupSemigroup p hp t ht F).1 u:=by
  let μ:=actualPalmMarkedTransitionMeasure p hp t ht u
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedTransitionProbability p hp t ht u
  let G:=fun N=>actualPalmMarkedTruncate (actualPalmCountBox N) F
  have hG:∀N,(fun z=>(G N).1 z)=ᶠ[ae μ] fun z=>if z.2∈actualPalmCountBox N then F.1 z else 0:=
    fun N=>Eventually.of_forall (actualPalmMarkedTruncateApply (actualPalmCountBox N) F)
  have hmeas:∀N,AEStronglyMeasurable (fun z=>(G N).1 z) μ:=
    fun N=>(actualPalmMarkedSupObservableMeasurable (G N)).stronglyMeasurable.aestronglyMeasurable
  have hdom:∀N,∀ᵐz∂μ,‖(G N).1 z‖≤‖F.1‖:=by
    intro N
    filter_upwards [hG N] with z hz
    rw [hz];split_ifs
    · exact lp.norm_apply_le_norm (by simp) F.1 z
    · simp
  have hlim:∀ᵐz∂μ,Tendsto (fun N=>(G N).1 z) atTop (𝓝 (F.1 z)):=by
    apply Eventually.of_forall
    intro z
    apply tendsto_const_nhds.congr'
    filter_upwards [actualPalmCountBoxEventually z.2] with N hN
    rw [actualPalmMarkedTruncateApply,if_pos hN]
  have hI:=tendsto_integral_of_dominated_convergence (fun _:ActualPalmMarkedState=>‖F.1‖) hmeas (integrable_const _) hdom hlim
  have hP:=actualPalmMarkedTruncateSemigroupLimit p hp t ht u F
  have he:∀N,(∫z,(G N).1 z ∂μ)=(actualPalmMarkedInfiniteSupSemigroup p hp t ht (G N)).1 u:=
    fun N=>actualPalmMarkedTruncateIntegral p hp t ht u F (actualPalmCountBox N)
  simp_rw [he] at hI
  exact tendsto_nhds_unique hI hP

#print axioms actualPalmCountBoxEventually
#print axioms actualPalmMarkedTransitionSupIntegral
end
end ASEPTwoPin
