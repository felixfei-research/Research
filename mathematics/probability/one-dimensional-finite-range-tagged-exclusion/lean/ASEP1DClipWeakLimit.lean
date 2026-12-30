import ASEP1DClipWeakL1
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
def lp2to1 {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ] (u:Lp ℝ 2 μ):Lp ℝ 1 μ :=
  ((Lp.memLp u).mono_exponent (by norm_num)).toLp (u:α→ℝ)
theorem lp2to1_ae {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ] (u:Lp ℝ 2 μ):
    ∀ᵐx ∂μ,lp2to1 μ u x=u x:=MemLp.coeFn_toLp _
theorem lp2to1_dist {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ] (u v:Lp ℝ 2 μ):
    dist (lp2to1 μ u) (lp2to1 μ v)=∫x,|u x-v x|∂μ:=by
  rw [dist_eq_norm]
  let h:=((Lp.memLp (lp2to1 μ u)).sub (Lp.memLp (lp2to1 μ v)))
  have E: h.toLp ((lp2to1 μ u:α→ℝ)-(lp2to1 μ v:α→ℝ))=lp2to1 μ u-lp2to1 μ v:=by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp h,Lp.coeFn_sub (lp2to1 μ u) (lp2to1 μ v)] with x hx hy
    exact hx.trans hy.symm
  rw [←E,actualPalmRealLpOneIntegral]
  apply integral_congr_ae
  filter_upwards [lp2to1_ae μ u,lp2to1_ae μ v] with x hx hy
  simp only [Pi.sub_apply,hx,hy]
theorem clipping_weakLimits_cauchy {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    (U:ℕ→Lp ℝ 2 μ) (w:ℕ→Lp ℝ 2 μ) (K:ℝ) (hK:0≤K)
    (hU:∀n,(∫x,|U n x|^(3/2:ℝ)∂μ)≤K)
    (hW:∀i v,Tendsto (fun n=>inner ℝ v (clipLp μ i (U n))) atTop (𝓝 (inner ℝ v (w i)))):
    CauchySeq (fun i=>lp2to1 μ (w i)):=by
  have H(i j:ℕ):dist (lp2to1 μ (w i)) (lp2to1 μ (w j))≤K/((i:ℝ)+1)+K/((j:ℝ)+1):=by
    rw [lp2to1_dist]
    apply weakL2_diff_L1lower μ (fun n=>clipLp μ i (U n)) (fun n=>clipLp μ j (U n)) _ _ (hW i) (hW j)
    intro n
    let a:=fun x=>clipLp μ i (U n) x
    let b:=fun x=>clipLp μ j (U n) x
    let c:=fun x=>U n x
    have ha:Integrable a μ:=(Lp.memLp (clipLp μ i (U n))).integrable (by norm_num)
    have hb:Integrable b μ:=(Lp.memLp (clipLp μ j (U n))).integrable (by norm_num)
    have hc:Integrable c μ:=(Lp.memLp (U n)).integrable (by norm_num)
    change (∫x,|a x-b x|∂μ)≤_
    calc
      _ ≤ ∫x,|c x-a x|+|c x-b x|∂μ:=integral_mono (ha.sub hb).abs ((hc.sub ha).abs.add (hc.sub hb).abs) (fun x=>by
        change |a x-b x|≤_
        rw [show a x-b x=(a x-c x)+(c x-b x) by ring]
        exact (abs_add_le _ _).trans (by rw [abs_sub_comm (a x) (c x)]))
      _ = (∫x,|c x-a x|∂μ)+(∫x,|c x-b x|∂μ):=integral_add (hc.sub ha).abs (hc.sub hb).abs
      _ ≤ _:=add_le_add (clipLp_tail μ i (U n) K (hU n)) (clipLp_tail μ j (U n) K (hU n))
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩:=exists_nat_gt (2*K/ε)
  refine ⟨N,fun i hi j hj=>lt_of_le_of_lt (H i j) ?_⟩
  have B(k:ℕ)(hk:N≤k):K/((k:ℝ)+1)<ε/2:=by
    rw [div_lt_iff₀ (by positivity)]
    have hx:2*K/ε<(k:ℝ)+1:=lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk)
    rw [div_lt_iff₀ hε] at hx
    nlinarith
  linarith [B i hi,B j hj]
#print axioms lp2to1_ae
#print axioms lp2to1_dist
#print axioms clipping_weakLimits_cauchy
end
end ASEP1D
