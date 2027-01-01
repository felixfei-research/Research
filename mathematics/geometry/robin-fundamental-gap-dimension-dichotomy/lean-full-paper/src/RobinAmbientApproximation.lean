import RobinAmbientMollifier
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 1000000
theorem dilation_mollify_ae (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {s ε : ℝ} (hs : 0<s) (hs1 : s<1) (hε : 0<ε) (u : BulkL2 K.carrier) :
    (dilationOp K hc hs hs1 (robinMollOp K ε hε u):Point dim→ℝ)=ᵐ[BulkMeasure K.carrier]
      robinMollFun K ε hε u ∘ dilation c s := by
  let f := robinMollFun K ε hε u
  have hf : MemLp f 2 (BulkMeasure K.carrier) :=
    cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet
      (robin_mollFun_smooth K ε hε u).continuous
  change (dilationOpFun K hc hs hs1 (hf.toLp f):Point dim→ℝ)=ᵐ[BulkMeasure K.carrier] f ∘ dilation c s
  rw [dilation_op_actual]
  exact MemLp.coeFn_toLp _

theorem ambient_approximation_eq (D A : Region dim) (hDA : D.carrier⊆A.carrier) {c : Point dim} (hc : c∈D.carrier)
    {s ε : ℝ} (hs : 0<s) (hs1 : s<1) (hε : 0<ε) (u : BulkL2 D.carrier) :
    ambientEmbed D A (dilationOp D hc hs hs1 (robinMollOp D ε hε u))=
      ambientCut D A (dilationOp A (hDA hc) hs hs1 (robinMollOp A ε hε (ambientEmbed D A u))) := by
  let v := dilationOp D hc hs hs1 (robinMollOp D ε hε u)
  let w := dilationOp A (hDA hc) hs hs1 (robinMollOp A ε hε (ambientEmbed D A u))
  apply Lp.ext
  have hV := (ae_eq_restrict_iff_indicator_ae_eq D.open_carrier.measurableSet).mp
    (dilation_mollify_ae D hc hs hs1 hε u)
  have hV' := ae_restrict_of_ae (s:=A.carrier) hV
  have hW := dilation_mollify_ae A (hDA hc) hs hs1 hε (ambientEmbed D A u)
  have hF := ambient_mollFun_eq D A hDA ε hε u
  filter_upwards [ambient_embed_ae D A v,ambient_cut_ae D A w,hV',hW] with z h0 h1 h2 h3
  rw [h0,h1,h2]
  by_cases hz:z∈D.carrier
  · rw [indicator_of_mem hz,indicator_of_mem hz]
    change robinMollFun D ε hε u (dilation c s z)=w z
    rw [h3,Function.comp_apply,hF]
  · rw [indicator_of_notMem hz,indicator_of_notMem hz]
#print axioms dilation_mollify_ae
#print axioms ambient_approximation_eq
end RobinFull
