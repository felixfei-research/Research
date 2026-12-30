import ASEP1DWeightedRateLimit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem weightedRatePartition_tendsto (s t:NNReal) (hst:s≤t) (g r:NNReal→ℝ) (C P:ℝ) (hC:0≤C) (hP:0≤P)
    (hg:∀v,|g v|≤C) (hr:∀v,|r v|≤P)
    (hI:∀a b:NNReal,IntervalIntegrable (fun v:ℝ=>r v.toNNReal) volume (a:ℝ) (b:ℝ))
    (hIg:∀a b:NNReal,IntervalIntegrable (fun v:ℝ=>g v.toNNReal*r v.toNNReal) volume (a:ℝ) (b:ℝ))
    (hG1:∀t:NNReal,0<t→∃b,leftConstantAt g t b)
    (hG2:∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→g v=g t):
    Tendsto (fun n=>weightedRatePartition s t n g r) atTop (𝓝 (∫v in (s:ℝ)..(t:ℝ),g v.toNNReal*r v.toNNReal)):=by
  have hF:=localJumps_finite g (fun t ht=>by obtain ⟨b,l,hl,hb⟩:=hG1 t ht;exact ⟨l,hl,b,hb⟩) hG2 t
  let J:=hF.toFinset
  let K:ℝ:=(J.card:ℝ)*(2*C*P)
  have hK:0≤K:=by unfold K;positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [rankMeshWidth_small s t hst (ε/(K+1)) (div_pos hε (by linarith))] with n hn
  rw [Real.dist_eq]
  apply (weightedRatePartition_error s t hst n g r C P hC hP hg hr hI hIg hG1 hG2 J (fun v hv h=>(Set.Finite.mem_toFinset hF).mpr ⟨hv,h⟩)).trans_lt
  have H: (rankMeshWidth s t n:ℝ)*(K+1)<ε:=(lt_div_iff₀ (by linarith:0<K+1)).mp hn
  have hd:(0:ℝ)≤(rankMeshWidth s t n:ℝ):=(rankMeshWidth s t n).2
  change _ < ε
  calc
    _=K*(rankMeshWidth s t n:ℝ):=by unfold K;ring
    _≤(rankMeshWidth s t n:ℝ)*(K+1):=by nlinarith
    _<ε:=H
#print axioms weightedRatePartition_tendsto
end
end ASEP1D
