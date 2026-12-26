import KleinGordonPhysicalHistoryAnalytic

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1600000

noncomputable def analyticPhysicalDerivativeKernel (c : ℕ→ℂ) (U : ℂ→Wiener) (z : ℂ) : Wiener :=
  ∑' n,historyKernelCoeff (shiftedOddCoefficient c) n • analyticBorelFold U (n+2) z

/-- Exact factor of p in the full physical short-lag derivative kernel
under real ray scaling. The genuine factorial majorant controls summation. -/
theorem actual_ray_kernel_matches_complex (c : ℕ→ℂ) (U : ℂ→Wiener)
    (p : ℂ) (hp : p≠0) (f : ℝ→Wiener) (hf : BoundedIntegrable f) (hfc : Causal f)
    (T t L : ℝ) (ht : t∈Icc 0 T) (htL : t≤L) (hL : 1≤L)
    (hB : ∀ s∈Icc 0 L,‖f s‖≤L) (hc : ∀ n,‖shiftedOddCoefficient c n‖≤L^(n+1))
    (hmatch : ∀ s∈Icc 0 T, f s=p • U ((s:ℂ)*p)) :
    rayDerivativeKernel (shiftedOddCoefficient c) f t=p • analyticPhysicalDerivativeKernel c U ((t:ℂ)*p) := by
  let d := shiftedOddCoefficient c
  let A : ℕ→Wiener := fun n=>historyKernelCoeff d n • analyticBorelFold U (n+2) ((t:ℂ)*p)
  have he : ∀ n,historyKernelCoeff d n • rayFold f (n+2) t=p • A n := by
    intro n
    rw [actual_rayFold_matches_complex U p f T hfc hmatch _ t ht,smul_smul]
    change _=p • (historyKernelCoeff d n • analyticBorelFold U (n+2) ((t:ℂ)*p))
    rw [smul_smul,mul_comm]
  have hs : Summable (fun n=>‖historyKernelCoeff d n • rayFold f (n+2) t‖) :=
    (rayEnvelope_summable L).of_nonneg_of_le (fun _=>norm_nonneg _) (rayKernel_term_bound f hf hfc d L hL hB hc t ⟨ht.1,htL⟩)
  have hA : Summable (fun n=>‖A n‖) := by
    apply (hs.mul_left ‖p‖⁻¹).congr
    intro n
    rw [he,norm_smul,←mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp),one_mul]
  unfold rayDerivativeKernel analyticPhysicalDerivativeKernel
  change (∑' n,historyKernelCoeff d n • rayFold f (n+2) t)=p • ∑' n,A n
  change _=(ContinuousLinearMap.lsmul ℂ ℂ p : Wiener→L[ℂ] Wiener) (∑' n,A n)
  rw [ContinuousLinearMap.map_tsum _ hA.of_norm]
  exact tsum_congr he

theorem actual_full_source_analyticAt_nonzero (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p0 : ℂ) (hp0 : p0∈FirstOpenDomain) (hp00 : p0≠0) :
    AnalyticAt ℂ (nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc)) p0 := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let d := shiftedOddCoefficient c
  obtain ⟨a,b,ha,hab,hb,W,hW,hState⟩ := actual_local_history_family c C q hc3 hC hq hc p0 hp0 hp00
  have halign := actual_history_family_aligned c C q hc3 hC hq hc p0 hp0 a b ha hab hb W hW hState
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  have hb0 : 0≤b := ha.le.trans hab
  let B := actualHistorySource b 1 hb0 zero_le_one d
  let e : Icc (0:ℝ) 1 := ⟨1,zero_le_one,le_rfl⟩
  have hB : AnalyticAt ℂ (fun p=>B (W p)) p0 :=
    AnalyticAt.comp (f:=W) (actualHistorySource_entire b 1 hb0 zero_le_one d L hL hcoef (W p0)) hW
  have hS : AnalyticAt ℂ (fun p=>B (W p) e) p0 :=
    AnalyticAt.comp (g:=fun w : HistorySpace 1=>w e) (f:=fun p=>B (W p)) (x:=p0)
      (ContinuousLinearMap.analyticAt (𝕜:=ℂ) (E:=HistorySpace 1) (F:=Wiener) (ContinuousMap.evalCLM ℂ e) _) hB
  have hi : AnalyticAt ℂ (fun p:ℂ=>p⁻¹) p0 := analyticAt_id.inv hp00
  apply (hi.smul hS).congr
  have hD : ∀ᶠ p in nhds p0,p∈FirstOpenDomain := isOpen_firstOpenDomain.mem_nhds hp0
  have hN : ∀ᶠ p in nhds p0,p≠0 := isOpen_ne.mem_nhds hp00
  filter_upwards [halign,hD,hN] with p hpMatch hpD hp
  let g := segmentCutoff b hb0 (W p)
  have hgc : Causal g := segmentCutoff_causal b hb0 (W p)
  have hs : Summable (fun j=>‖if 3≤j ∧ Odd j then c j • analyticBorelFold U j p else 0‖) := by
    rcases hpD with hn|hd
    · exact (actual_extended_nonreal_integral_equation c C q hc3 hC hq hc p hn).2.1
    · have hgood : diskRayGood 1 p := by
        refine ⟨hp,?_⟩
        simpa only [one_pow,mul_one,firstOddResonance_sq] using (sq_lt_sq₀ (norm_nonneg p) ((norm_nonneg p).trans hd.le)).2 hd
      exact (actual_disk_integral_equation c C q hc3 hC hq hc p hgood).2.1
  have hsource := actual_ray_source_matches_complex c U p g 1 hgc hpMatch 1 ⟨zero_le_one,le_rfl⟩ (by simpa only [Complex.ofReal_one,one_mul] using hs)
  change p⁻¹ • B (W p) e=nonlinearAnalyticSource c U p
  rw [actualHistorySource_matches b 1 hb0 zero_le_one d L hL hcoef]
  change p⁻¹ • rayNonlinear d g 1=_
  rw [hsource,Complex.ofReal_one,one_mul,smul_smul,inv_mul_cancel₀ hp,one_smul]

theorem actual_physical_kernel_analyticAt_nonzero (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p0 : ℂ) (hp0 : p0∈FirstOpenDomain) (hp00 : p0≠0) :
    AnalyticAt ℂ (analyticPhysicalDerivativeKernel c (diskExtendedBorel c C q hc3 hC hq hc)) p0 := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let d := shiftedOddCoefficient c
  obtain ⟨a,b,ha,hab,hb,W,hW,hState⟩ := actual_local_history_family c C q hc3 hC hq hc p0 hp0 hp00
  have halign := actual_history_family_aligned c C q hc3 hC hq hc p0 hp0 a b ha hab hb W hW hState
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  have hb0 : 0≤b := ha.le.trans hab
  let B := actualHistoryKernel b 1 hb0 zero_le_one d
  let e : Icc (0:ℝ) 1 := ⟨1,zero_le_one,le_rfl⟩
  have hB : AnalyticAt ℂ (fun p=>B (W p)) p0 :=
    AnalyticAt.comp (f:=W) (actualHistoryKernel_entire b 1 hb0 zero_le_one d L hL hcoef (W p0)) hW
  have hS : AnalyticAt ℂ (fun p=>B (W p) e) p0 :=
    AnalyticAt.comp (g:=fun w : HistorySpace 1=>w e) (f:=fun p=>B (W p)) (x:=p0)
      (ContinuousLinearMap.analyticAt (𝕜:=ℂ) (E:=HistorySpace 1) (F:=Wiener) (ContinuousMap.evalCLM ℂ e) _) hB
  have hi : AnalyticAt ℂ (fun p:ℂ=>p⁻¹) p0 := analyticAt_id.inv hp00
  apply (hi.smul hS).congr
  have hN : ∀ᶠ p in nhds p0,p≠0 := isOpen_ne.mem_nhds hp00
  filter_upwards [halign,hN] with p hpMatch hp
  let g := segmentCutoff b hb0 (W p)
  let Q := max L ‖W p‖
  have hQ : 1≤Q := hL.trans (le_max_left _ _)
  have hLQ : L≤Q := le_max_left _ _
  have hWQ : ‖W p‖≤Q := le_max_right _ _
  have hdQ : ∀ n,‖d n‖≤Q^(n+1) := fun n=>(hcoef n).trans (pow_le_pow_left₀ (by linarith) hLQ _)
  have hker := actual_ray_kernel_matches_complex c U p hp g (segmentCutoff_BI b hb0 (W p))
    (segmentCutoff_causal b hb0 (W p)) 1 1 Q ⟨zero_le_one,le_rfl⟩ hQ hQ
    (fun s _=>(segmentCutoff_bound b hb0 (W p) s).trans hWQ) hdQ hpMatch
  change p⁻¹ • B (W p) e=analyticPhysicalDerivativeKernel c U p
  rw [actualHistoryKernel_matches b 1 hb0 zero_le_one d L hL hcoef]
  change p⁻¹ • rayDerivativeKernel d g 1=_
  rw [hker,Complex.ofReal_one,one_mul,smul_smul,inv_mul_cancel₀ hp,one_smul]

end KGActual
#print axioms KGActual.actual_full_source_analyticAt_nonzero
#print axioms KGActual.actual_physical_kernel_analyticAt_nonzero
