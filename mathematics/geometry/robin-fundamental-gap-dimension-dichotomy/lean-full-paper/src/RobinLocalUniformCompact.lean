import RobinLocalUniformConvergence
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace RobinFull
set_option maxHeartbeats 1500000
theorem eventually_bounded_real_global (a:ℕ→ℝ) (h:∃ C:ℝ,∀ᶠ n in atTop,|a n|≤C) :
    ∃ C:ℝ,∀ n,|a n|≤C := by
  obtain ⟨C,hC⟩:=h
  obtain ⟨N,hN⟩:=eventually_atTop.mp hC
  let B:=max C (∑ n∈Finset.range N,|a n|)
  refine ⟨B,fun n=>?_⟩
  by_cases hn:n<N
  · exact (Finset.single_le_sum (f:=fun n=>|a n|) (fun n _=>abs_nonneg _) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
  · exact (hN n (le_of_not_gt hn)).trans (le_max_left _ _)
theorem local_uniform_compact {J:Set ℝ} (hJ:IsOpen J) (hConv:Convex ℝ J)
    {N:ℕ} (f:ℕ→Fin N→ℝ→ℝ)
    (hLip:∀ i a b,a∈J→b∈J→∃ C:NNReal,∀ᶠ n in atTop,LipschitzOnWith C (f n i) (Icc a b))
    (hBound:∀ i x,x∈J→∃ C:ℝ,∀ᶠ n in atTop,|f n i x|≤C) :
    ∃ (φ:ℕ→ℕ) (F:Fin N→ℝ→ℝ),StrictMono φ ∧
      (∀ i x,x∈J→Tendsto (fun n=>f (φ n) i x) atTop (𝓝 (F i x))) ∧
      (∀ i a b,a∈J→b∈J→TendstoUniformlyOn (fun n=>f (φ n) i) (F i) atTop (Icc a b)) := by
  classical
  let g (n:ℕ) (p:Fin N×ℚ):ℝ:=if (p.2:ℝ)∈J then f n p.1 p.2 else 0
  have hB (p:Fin N×ℚ):∃ C:ℝ,∀ n,|g n p|≤C := by
    apply eventually_bounded_real_global
    by_cases hp:(p.2:ℝ)∈J
    · obtain ⟨C,hC⟩:=hBound p.1 p.2 hp
      exact ⟨C,hC.mono fun n hn=>by simpa [g,hp] using hn⟩
    · exact ⟨0,Eventually.of_forall fun n=>by simp [g,hp]⟩
  choose B hB using hB
  have hComp:IsCompact {z:(Fin N×ℚ)→ℝ|∀ p,z p∈Icc (-B p) (B p)}:=isCompact_pi_infinite fun _=>isCompact_Icc
  obtain ⟨G,hG,φ,hφ,hLim⟩:=hComp.tendsto_subseq (fun n p=>abs_le.mp (hB p n))
  have hRat (i:Fin N) (q:ℚ) (hq:(q:ℝ)∈J):CauchySeq (fun n=>f (φ n) i q) := by
    have H: Tendsto (fun n=>g (φ n) (i,q)) atTop (𝓝 (G (i,q))):=(tendsto_pi_nhds.mp hLim) (i,q)
    exact (show Tendsto (fun n=>f (φ n) i q) atTop (𝓝 (G (i,q))) by simpa [g,hq] using H).cauchySeq
  have hL (i:Fin N) (a b:ℝ) (ha:a∈J) (hb:b∈J):∃ C:NNReal,∀ᶠ n in atTop,LipschitzOnWith C (f (φ n) i) (Icc a b) := by
    obtain ⟨C,hC⟩:=hLip i a b ha hb
    exact ⟨C,hφ.tendsto_atTop.eventually hC⟩
  have hF (i:Fin N) (x:ℝ):∃ y:ℝ,x∈J→Tendsto (fun n=>f (φ n) i x) atTop (𝓝 y) := by
    by_cases hx:x∈J
    · obtain ⟨y,hy⟩:=cauchySeq_tendsto_of_complete (local_lip_rational_cauchy hJ (hL i) (hRat i) hx)
      exact ⟨y,fun _=>hy⟩
    · exact ⟨0,fun H=>False.elim (hx H)⟩
  choose F hF using hF
  refine ⟨φ,F,hφ,hF,fun i a b ha hb=>?_⟩
  obtain ⟨C,hC⟩:=hL i a b ha hb
  exact local_lip_pointwise_uniform hC (fun x hx=>hF i x (hConv.ordConnected.out ha hb hx))
#print axioms eventually_bounded_real_global
#print axioms local_uniform_compact
end RobinFull
