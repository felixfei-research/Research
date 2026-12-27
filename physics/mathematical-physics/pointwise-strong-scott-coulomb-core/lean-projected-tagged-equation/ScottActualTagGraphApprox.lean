import ScottCurriedTagGraphMap
import ScottDerivedGradientGraph

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
local notation "L" => Lp H 2 (volume:Measure (Space 3))
local notation "A" => actualFreeKinetic (H:=H) (d:=3)
set_option maxHeartbeats 1200000

theorem actual_tag_negLap_eq (G:Space 3→H):
    componentNegLap Finset.univ G=ScottFourier.realNegLap G:=rfl

/-- Actual physical H² graph yields the exact analytic tag-space
graph approximation used by local Caccioppoli and cutoff estimates. -/
theorem actual_free_tag_graph_approx (u:(A).domain):
    ∃ seq:ℕ→Space 3→H,ScottFourier.TagGraphApprox (u:L) (A u) seq:=by
  let q:=smooth_compact_component_graph_sequence Finset.univ u
  let G:=q.seq
  let hG (n:ℕ):ContDiff ℝ 2 (G n):=(contDiff_infty.mp (q.smooth n)) 2
  let hMem (n:ℕ):MemLp (G n) 2 volume:=(hG n).continuous.memLp_of_hasCompactSupport (q.compact n)
  let hLap (n:ℕ):MemLp (ScottFourier.realNegLap (G n)) 2 volume:=by
    rw [←actual_tag_negLap_eq]
    exact component_lap_memLp Finset.univ _ (compact_diagonal_memLp _ (hG n) (q.compact n))
  have hu:Tendsto (fun n=>(hMem n).toLp (G n)) atTop (𝓝 (u:L)):=q.strongU
  have hK:Tendsto (fun n=>(hLap n).toLp (ScottFourier.realNegLap (G n))) atTop (𝓝 (A u)):=by
    rw [←component_full_eq u]
    refine q.strongComponent.congr ?_
    intro n
    apply Lp.ext
    exact (compact_component_ae Finset.univ (G n) (hG n) (q.compact n)).trans
      ((hLap n).coeFn_toLp.symm)
  have hU:=Lp.memLp (u:L)
  have hT:=Lp.memLp (A u)
  refine ⟨G,⟨hU,hT,fun n=>⟨hG n,q.compact n⟩,hMem,hLap,?_,?_⟩⟩
  · have h:=((tendsto_iff_norm_sub_tendsto_zero.mp hu).pow 2)
    rw [show (0:ℝ)^2=0 by norm_num] at h
    refine h.congr ?_
    intro n
    rw [←Lp.toLp_coeFn (u:L) hU,←MemLp.toLp_sub,l2_norm_sq_physical,Lp.toLp_coeFn]
    rfl
  · have h:=((tendsto_iff_norm_sub_tendsto_zero.mp hK).pow 2)
    rw [show (0:ℝ)^2=0 by norm_num] at h
    refine h.congr ?_
    intro n
    rw [←Lp.toLp_coeFn (A u) hT,←MemLp.toLp_sub,l2_norm_sq_physical,Lp.toLp_coeFn]
    rfl

end
end ScottKinetic
#print axioms ScottKinetic.actual_free_tag_graph_approx
