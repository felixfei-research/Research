import ASEPActualPalmArrowCutoffExhaustion
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1500000

theorem actualPalmUniformSeriesConvergence {X:Type*} (a:ℕ→ℕ→X→ℂ) (c:ℕ→X→ℂ) (b:ℕ→ℝ)
    (hb:Summable b) (ha:∀n k x,‖a n k x‖≤b k) (hc:∀k x,‖c k x‖≤b k)
    (he:∀k,∀ᶠn in atTop,a n k=c k) :
    ∀ ε:ℝ,0<ε→∀ᶠn in atTop,∀x,‖(∑'k,a n k x)-(∑'k,c k x)‖<ε:=by
  intro ε hε
  have ht: Tendsto (fun N:ℕ=>∑'k,b (k+N)) atTop (𝓝 0):=by
    have heq:∀N:ℕ,(∑'k,b (k+N))=(∑'k,b k)-∑k∈Finset.range N,b k:=fun N=>by linarith [hb.sum_add_tsum_nat_add N]
    simp_rw [heq]
    have hcst : Tendsto (fun _:ℕ=>∑'k,b k) atTop (𝓝 (∑'k,b k)):=tendsto_const_nhds
    have hs : Tendsto (fun n:ℕ=>∑ k∈Finset.range n,b k) atTop (𝓝 (∑'k,b k)):=hb.hasSum.tendsto_sum_nat
    simpa only [sub_self] using hcst.sub hs
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp ht (ε/2) (by positivity)
  have htail: (∑'k,b (k+N))<ε/2:=by
    have h:=hN N le_rfl
    rw [Real.dist_eq,sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  filter_upwards [(Filter.eventually_all_finset (Finset.range N)).mpr (fun k _=>he k)] with n hn
  intro x
  have hsa:Summable (fun k=>a n k x):=hb.of_norm_bounded (fun k=>ha n k x)
  have hsc:Summable (fun k=>c k x):=hb.of_norm_bounded (fun k=>hc k x)
  have hsum:∑k∈Finset.range N,a n k x=∑k∈Finset.range N,c k x:=Finset.sum_congr rfl (fun k hk=>congrFun (hn k hk) x)
  rw [←hsa.sum_add_tsum_nat_add N,←hsc.sum_add_tsum_nat_add N,hsum,add_sub_add_left_eq_sub]
  have hsa':Summable (fun k=>a n (k+N) x):=(summable_nat_add_iff N).mpr hsa
  have hsc':Summable (fun k=>c (k+N) x):=(summable_nat_add_iff N).mpr hsc
  have hsb':Summable (fun k=>b (k+N)):=(summable_nat_add_iff N).mpr hb
  have h1:‖∑'k,a n (k+N) x‖≤∑'k,b (k+N):=
    (norm_tsum_le_tsum_norm (summable_norm_iff.mpr hsa')).trans
      (Summable.tsum_le_tsum (fun k=>ha n (k+N) x) (summable_norm_iff.mpr hsa') hsb')
  have h2:‖∑'k,c (k+N) x‖≤∑'k,b (k+N):=
    (norm_tsum_le_tsum_norm (summable_norm_iff.mpr hsc')).trans
      (Summable.tsum_le_tsum (fun k=>hc (k+N) x) (summable_norm_iff.mpr hsc') hsb')
  exact (norm_sub_le _ _).trans_lt (by linarith)

#print axioms actualPalmUniformSeriesConvergence
end
end ASEPTwoPin
