import ASEPFiniteRangeMarkedTruncateLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

theorem asepFiniteRangeCountBoxEventually (D:Finset Site) (c:ASEPFiniteRangeCountRegister D):∀ᶠN:ℕ in atTop,c∈asepFiniteRangeCountBox D N:=by
  refine eventually_atTop.mpr ⟨(∑i:{z:Site // z∈D},c i)+1,fun N hN=>?_⟩
  rw [asepFiniteRangeCountBoxMem]
  intro i
  have h: c i≤∑j:{z:Site // z∈D},c j:=Finset.single_le_sum (fun j _=>Nat.zero_le (c j)) (Finset.mem_univ i)
  omega

theorem asepFiniteRangeMarkedTransitionSupIntegral (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ASEPFiniteRangeMarkedState D) (F:(asepFiniteRangeMarkedSupClosure D)):
    (∫z,F.1 z ∂asepFiniteRangeMarkedTransitionMeasure D p hp t ht u)=
      (asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht F).1 u:=by
  let μ:=asepFiniteRangeMarkedTransitionMeasure D p hp t ht u
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedTransitionProbability D p hp t ht u
  let G:=fun N=>asepFiniteRangeMarkedTruncate D (asepFiniteRangeCountBox D N) F
  have hG:∀N,(fun z=>(G N).1 z)=ᶠ[ae μ] fun z=>if z.2∈asepFiniteRangeCountBox D N then F.1 z else 0:=
    fun N=>Eventually.of_forall (asepFiniteRangeMarkedTruncateApply D (asepFiniteRangeCountBox D N) F)
  have hmeas:∀N,AEStronglyMeasurable (fun z=>(G N).1 z) μ:=
    fun N=>(asepFiniteRangeMarkedSupObservableMeasurable D (G N)).stronglyMeasurable.aestronglyMeasurable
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
    filter_upwards [asepFiniteRangeCountBoxEventually D z.2] with N hN
    rw [asepFiniteRangeMarkedTruncateApply,if_pos hN]
  have hI:=tendsto_integral_of_dominated_convergence (fun _:ASEPFiniteRangeMarkedState D=>‖F.1‖) hmeas (integrable_const _) hdom hlim
  have hP:=asepFiniteRangeMarkedTruncateSemigroupLimit D p hp t ht u F
  have he:∀N,(∫z,(G N).1 z ∂μ)=(asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (G N)).1 u:=
    fun N=>asepFiniteRangeMarkedTruncateIntegral D p hp t ht u F (asepFiniteRangeCountBox D N)
  simp_rw [he] at hI
  exact tendsto_nhds_unique hI hP

#print axioms asepFiniteRangeCountBoxEventually
#print axioms asepFiniteRangeMarkedTransitionSupIntegral
end
end ASEPTwoPin
