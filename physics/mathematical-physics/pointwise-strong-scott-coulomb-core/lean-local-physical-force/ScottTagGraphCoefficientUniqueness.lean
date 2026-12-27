import ScottPhysicalCutoffRepulsionRep

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {H K:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
    [NormedAddCommGroup K][InnerProductSpace ℂ K][CompleteSpace K]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
local instance : InnerProductSpace ℝ K := InnerProductSpace.complexToReal
local notation "L" => Lp H 2 (volume:Measure (Space 3))
local notation "L'" => Lp K 2 (volume:Measure (Space 3))
local notation "B'" => actualFreeKinetic (H:=K) (d:=3)
set_option maxHeartbeats 1200000

/-- Strong physical tag graph limits are compatible with bounded
coefficient maps, even when the two approximating sequences differ,
by uniqueness in the actual tag kinetic graph. -/
theorem actual_tag_graph_coefficient_unique (S:H→L[ℂ] K)
    (G T:Space 3→H)(seq:ℕ→Space 3→H)(h:ScottFourier.TagGraphApprox G T seq)
    (G' T':Space 3→K)(seq':ℕ→Space 3→K)(h':ScottFourier.TagGraphApprox G' T' seq')
    (hG:G'=ᵐ[volume] fun x=>S (G x)):
    T'=ᵐ[volume] fun x=>S (T x):=by
  obtain ⟨v,hv,hTv⟩:=tag_graph_approx_actual_domain G T seq h
  obtain ⟨w,hw,hTw⟩:=tag_graph_approx_actual_domain G' T' seq' h'
  let P:=S.compLpL 2 (volume:Measure (Space 3))
  have hg: P (h.hU.toLp G)=h'.hU.toLp G':=
    (coefficient_comp_toLp S h.hU).trans ((S.comp_memLp' h.hU).toLp_congr h'.hU hG.symm)
  have ht: P (h.hT.toLp T)=(S.comp_memLp' h.hT).toLp (S ∘ T):=coefficient_comp_toLp S h.hT
  obtain ⟨q,hq,hTq⟩:=(B').mem_graph_iff.mp (coefficient_free_graph S v)
  change (q:L')=P (v:L) at hq
  have hqw:q=w:=Subtype.ext (hq.trans ((congrArg P hv).trans (hg.trans hw.symm)))
  rw [hqw] at hTq
  have hTl:h'.hT.toLp T'=(S.comp_memLp' h.hT).toLp (S ∘ T):=
    hTw.symm.trans (hTq.trans ((congrArg P hTv).trans ht))
  have he:((h'.hT.toLp T'):Space 3→K)=ᵐ[volume] (S.comp_memLp' h.hT).toLp (S ∘ T):=by rw [hTl]
  exact h'.hT.coeFn_toLp.symm.trans (he.trans ((S.comp_memLp' h.hT).coeFn_toLp))

end
end ScottKinetic
#print axioms ScottKinetic.actual_tag_graph_coefficient_unique
