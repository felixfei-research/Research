import ScottGrowingCoreUncutCaccioppoli

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

/-- The actual inner cutoff graph is supported in B4, including the
negative-Laplacian graph limit. -/
theorem tag_cutoff_negLap_support (U T:Space→H)(P:Fin 3→Space→H)(b:Space→ℝ)
    {D:ℝ}(hB:TagCutoff b D)(hLs:∀ x,x∉ball (0:Space) 4→tagLaplacian b x=0)
    (x:Space)(hx:x∉ball (0:Space) 4):
    tagCutoffNegLap U T P b x=0:=by
  have hc:=tag_gradient_cross_pointwise b P x
  rw [←cutoffSlope_sq,hB.slopeSupport x hx] at hc
  have hzero:tagGradientCross b P x=0:=by
    simpa using hc
  simp [tagCutoffNegLap,hB.valueSupport x hx,hLs x hx,hzero]

/-- Every actual cutoff smooth approximation has the same support for
its negative Laplacian, derived by the second-order product formula. -/
theorem tag_cutoff_smooth_negLap_support (U:Space→H)(b:Space→ℝ){D:ℝ}
    (hU:ContDiff ℝ 2 U)(hB:TagCutoff b D)
    (hLs:∀ x,x∉ball (0:Space) 4→tagLaplacian b x=0)
    (x:Space)(hx:x∉ball (0:Space) 4):
    realNegLap (fun y=>b y • U y) x=0:=by
  rw [actual_smooth_cutoff_negLap U b hU hB.smooth]
  exact tag_cutoff_negLap_support U (realNegLap U) (fun i=>realDirDeriv U (tagBasis i)) b hB hLs x hx

/-- The compact cutoff graph has actual L¹ membership and approximation,
derived from the single uncut L² graph and bounded support. Thus the
Fourier calculation needs no independent L¹ tag-graph assumption. -/
theorem actual_cutoff_compact_l1_graph (U T:Space→H)(seq:ℕ→Space→H)
    (P:Fin 3→Space→H)(b:Space→ℝ){D L:ℝ}(hB:TagCutoff b D)(hL:0≤L)
    (hLb:∀ x,|tagLaplacian b x|≤L)
    (hLs:∀ x,x∉ball (0:Space) 4→tagLaplacian b x=0)
    (h:TagGraphApprox U T seq)(hP:TagGradientApprox P seq):
    let G:=fun x=>b x • U x
    let Tb:=tagCutoffNegLap U T P b
    let s:=fun n x=>b x • seq n x
    Integrable G ∧ MemLp G 2 volume ∧ Integrable Tb ∧ MemLp Tb 2 volume ∧
      (∀ n,ContDiff ℝ 2 (s n)) ∧ (∀ n,HasCompactSupport (s n)) ∧
      Tendsto (fun n=>∫ x:Space,‖s n x-G x‖) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫ x:Space,‖negLap (s n) x-Tb x‖) atTop (𝓝 0) :=by
  dsimp only
  let G:=fun x=>b x • U x
  let Tb:=tagCutoffNegLap U T P b
  let s:=fun n x=>b x • seq n x
  have hgraph:TagGraphApprox G Tb s:=actual_cutoff_graph_approx U T seq P b hB hL hLb h hP
  let B:=ball (0:Space) 4
  have hV:volume B≠∞:=measure_ball_lt_top.ne
  have hBS:MeasurableSet B:=measurableSet_ball
  have hSG:∀ᵐ x ∂volume,x∉B→G x=0:=ae_of_all _ (fun x hx=>by simp [G,hB.valueSupport x hx])
  have hST:∀ᵐ x ∂volume,x∉B→Tb x=0:=ae_of_all _ (fun x hx=>tag_cutoff_negLap_support U T P b hB hLs x hx)
  have hSs (n:ℕ):∀ᵐ x ∂volume,x∉B→s n x=0:=ae_of_all _ (fun x hx=>by simp [s,hB.valueSupport x hx])
  have hSTs (n:ℕ):∀ᵐ x ∂volume,x∉B→negLap (s n) x=0:=ae_of_all _
    (fun x hx=>tag_cutoff_smooth_negLap_support (seq n) b (h.smooth n).1 hB hLs x hx)
  exact ⟨(compact_l2_l1 G B hBS hV hgraph.hU hSG).1,hgraph.hU,
    (compact_l2_l1 Tb B hBS hV hgraph.hT hST).1,hgraph.hT,fun n=>(hgraph.smooth n).1,
    fun n=>(hgraph.smooth n).2,integrals_l1_tendsto_from_compact_l2 G s B hBS hV hgraph.hU hgraph.mem hSG hSs hgraph.err,
    integrals_l1_tendsto_from_compact_l2 Tb (fun n=>negLap (s n)) B hBS hV hgraph.hT hgraph.memT hST hSTs hgraph.errT⟩

end
end ScottFourier
#print axioms ScottFourier.actual_cutoff_compact_l1_graph
