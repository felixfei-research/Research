import ASEPFiniteRangeActualConditionalAnalyticKV
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepPositiveSequenceLimitUnique {F:Type*} [TopologicalSpace F] [T2Space F]
    (U:ℝ→F) (h:∀s:ℕ→ℝ,(∀n,0<s n)→Tendsto s atTop (𝓝 0)→∃u:F,Tendsto (fun n=>U (s n)) atTop (𝓝 u)):
    ∃u:F,∀s:ℕ→ℝ,(∀n,0<s n)→Tendsto s atTop (𝓝 0)→Tendsto (fun n=>U (s n)) atTop (𝓝 u):=by
  let r(n:ℕ):ℝ:=((n:ℝ)+1)⁻¹
  have hr:∀n,0<r n:=by intro n;unfold r;positivity
  have hr0:Tendsto r atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨u,hu⟩:=h r hr hr0
  refine ⟨u,fun s hs hs0=>?_⟩
  let w(n:ℕ):ℝ:=if n%2=0 then r (n/2) else s (n/2)
  have hw:∀n,0<w n:=by intro n;unfold w;split_ifs;exact hr _;exact hs _
  have hd:Tendsto (fun n:ℕ=>n/2) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro N
    apply eventually_atTop.mpr
    exact ⟨2*N,fun n hn=>by omega⟩
  have hw0:Tendsto w atTop (𝓝 0):=by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1:=Metric.tendsto_nhds.mp (hr0.comp hd) ε hε
    have h2:=Metric.tendsto_nhds.mp (hs0.comp hd) ε hε
    filter_upwards [h1,h2] with n hn hm
    unfold w
    split_ifs
    · exact hn
    · exact hm
  obtain ⟨v,hv⟩:=h w hw hw0
  have he:Tendsto (fun n:ℕ=>2*n) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro N
    exact eventually_atTop.mpr ⟨N,fun n hn=>by omega⟩
  have ho:Tendsto (fun n:ℕ=>2*n+1) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro N
    exact eventually_atTop.mpr ⟨N,fun n hn=>by omega⟩
  have hv1:Tendsto (fun n=>U (r n)) atTop (𝓝 v):=by
    apply (hv.comp he).congr'
    exact Eventually.of_forall fun n=>by change U (w (2*n))=U (r n);unfold w;rw [if_pos (by omega),show 2*n/2=n by omega]
  have hv2:Tendsto (fun n=>U (s n)) atTop (𝓝 v):=by
    apply (hv.comp ho).congr'
    exact Eventually.of_forall fun n=>by change U (w (2*n+1))=U (s n);unfold w;rw [if_neg (by omega),show (2*n+1)/2=n by omega]
  rw [tendsto_nhds_unique hv1 hu] at hv2
  exact hv2

#print axioms asepPositiveSequenceLimitUnique
end
end ASEPTwoPin
