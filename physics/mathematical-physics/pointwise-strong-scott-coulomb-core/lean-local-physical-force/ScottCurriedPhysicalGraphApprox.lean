import ScottBochnerProductRange
import ScottActualTagGraphApprox

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space (d+3)))
local notation "F" => Lp H 2 (volume:Measure (Space d))
local notation "T" => Lp F 2 (volume:Measure (Space 3))
local notation "A" => actualFreeKinetic (H:=H) (d:=d+3)
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
local instance : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
set_option maxHeartbeats 1200000

/-- Exact value and negative tag-Laplacian representatives of the
curried graph of an actual smooth compact physical field. -/
theorem compact_curried_graph_toLp (e:Fin (d+3)≃Fin d⊕Fin 3)(f:Space (d+3)→H)
    (hc:ContDiff ℝ ∞s f)(hs:HasCompactSupport f):
    let G:=compactSpectatorLp e f ((contDiff_infty.mp hc) 2) hs
    ∃ hG:MemLp G 2 volume,∃ hT:MemLp (ScottFourier.realNegLap G) 2 volume,
      hG.toLp G=physicalTaggedCurry (H:=H) e (compactSmoothL2 f ((contDiff_infty.mp hc) 0) hs) ∧
      hT.toLp _=physicalTaggedCurry (H:=H) e (compactComponentLp (selectedTagIndices e) f ((contDiff_infty.mp hc) 2) hs):=by
  intro G
  let V:=physicalTaggedCurry (H:=H) e (compactSmoothL2 f ((contDiff_infty.mp hc) 0) hs)
  let K:=physicalTaggedCurry (H:=H) e (compactComponentLp (selectedTagIndices e) f ((contDiff_infty.mp hc) 2) hs)
  have hV:V=ᵐ[volume] G:=physical_curry_compact_field_ae e f ((contDiff_infty.mp hc) 2) hs
  have hK:K=ᵐ[volume] ScottFourier.realNegLap G:=by
    let p:=componentNegLap (selectedTagIndices e) f
    have hp:=component_negLap_smooth_infty (selectedTagIndices e) f hc
    have hps:=component_negLap_compact (selectedTagIndices e) f hs
    have h0:compactComponentLp (selectedTagIndices e) f ((contDiff_infty.mp hc) 2) hs=
      compactSmoothL2 p ((contDiff_infty.mp hp) 0) hps:=rfl
    change physicalTaggedCurry (H:=H) e (compactComponentLp (selectedTagIndices e) f ((contDiff_infty.mp hc) 2) hs)=ᵐ[volume] _
    rw [h0]
    exact (physical_curry_compact_field_ae e p ((contDiff_infty.mp hp) 2) hps).mono (fun x hx=>
      hx.trans (compact_curried_tag_negLap e f hc hs x).symm)
  have hG:MemLp G 2 volume:=(Lp.memLp V).ae_eq hV
  have hT:MemLp (ScottFourier.realNegLap G) 2 volume:=(Lp.memLp K).ae_eq hK
  refine ⟨hG,hT,?_,?_⟩
  · apply Lp.ext
    exact hG.coeFn_toLp.trans hV.symm
  · apply Lp.ext
    exact hT.coeFn_toLp.trans hK.symm

/-- The actual smooth compact full physical sequence yields the
analytic Bochner tag-graph approximation, with the same physical
functions, hence available for the literal product-space repulsion proof. -/
theorem actual_curried_physical_graph_approx (e:Fin (d+3)≃Fin d⊕Fin 3)(u:(A).domain)
    (q:SmoothCompactComponentGraphSeq (selectedTagIndices e) u):
    let J:=physicalTaggedCurry (H:=H) e
    let seq:=fun n=>compactSpectatorLp e (q.seq n) ((contDiff_infty.mp (q.smooth n)) 2) (q.compact n)
    ScottFourier.TagGraphApprox (J (u:L)) (J (componentOnFull (selectedTagIndices e) u)) seq:=by
  intro J seq
  choose hG hT he using fun n=>compact_curried_graph_toLp e (q.seq n) (q.smooth n) (q.compact n)
  let U:=J (u:L)
  let T':=J (componentOnFull (selectedTagIndices e) u)
  have hU:Tendsto (fun n=>(hG n).toLp (seq n)) atTop (𝓝 U):=
    (J.continuous.continuousAt.tendsto.comp q.strongU).congr (fun n=>(he n).1.symm)
  have hL:Tendsto (fun n=>(hT n).toLp _) atTop (𝓝 T'):=
    (J.continuous.continuousAt.tendsto.comp q.strongComponent).congr (fun n=>(he n).2.symm)
  have hMU:=Lp.memLp U
  have hMT:=Lp.memLp T'
  refine ⟨hMU,hMT,fun n=>⟨compact_spectator_contDiff_two e _ (q.smooth n) (q.compact n),
    compact_spectator_lp_hasCompactSupport e _ _ (q.compact n)⟩,hG,hT,?_,?_⟩
  · have h:=((tendsto_iff_norm_sub_tendsto_zero.mp hU).pow 2)
    rw [show (0:ℝ)^2=0 by norm_num] at h
    refine h.congr ?_
    intro n
    rw [←Lp.toLp_coeFn U hMU,←MemLp.toLp_sub,l2_norm_sq_physical]
    rfl
  · have h:=((tendsto_iff_norm_sub_tendsto_zero.mp hL).pow 2)
    rw [show (0:ℝ)^2=0 by norm_num] at h
    refine h.congr ?_
    intro n
    rw [←Lp.toLp_coeFn T' hMT,←MemLp.toLp_sub,l2_norm_sq_physical]
    rfl

end
end ScottKinetic
#print axioms ScottKinetic.compact_curried_graph_toLp
#print axioms ScottKinetic.actual_curried_physical_graph_approx
