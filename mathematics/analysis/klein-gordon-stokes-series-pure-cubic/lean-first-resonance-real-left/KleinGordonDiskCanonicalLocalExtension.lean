import KleinGordonDiskFiniteIteration

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
theorem canonicalGermRay_disk_local_extension (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3) (hC : 0≤C) (hq : 0≤q)
    (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p0 : ℂ) (hp0 : diskRayGood 1 p0) :
    ∃ V : ℂ→Wiener,AnalyticAt ℂ V p0 ∧ ∀ᶠ p in nhds p0,p.im≠0→V p=canonicalGermRay c C q hc3 hC hq hc p 1 := by
  let t : ℝ := 1
  have ht : 0≤t := zero_le_one
  obtain ⟨a,b,ha,hab,htb,U,hU,hState⟩ := actual_disk_history_to_one c C q hc3 hC hq hc p0 hp0
  let tt : Icc 0 b := ⟨t,ht,htb⟩
  have hA : AnalyticAt ℂ (fun p=>U p tt) p0 :=
    AnalyticAt.comp (g:=fun v:HistorySpace b=>v tt) (f:=U) (x:=p0) (ContinuousLinearMap.analyticAt (𝕜:=ℂ) (E:=HistorySpace b) (F:=Wiener) (ContinuousMap.evalCLM ℂ tt) (U p0)) hU
  refine ⟨fun p=>U p tt,hA,?_⟩
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  let d := shiftedOddCoefficient c
  have hdOdd : ∀ n,¬Odd (n+3)→d n=0 := fun n hn=>if_neg hn
  filter_upwards [hState] with p hpState
  intro hp
  obtain ⟨hs,hseed⟩ := hpState
  let g := segmentCutoff b (ha.le.trans hab) (U p)
  let Q := max L ‖U p‖
  have hQ : 1≤Q := hL.trans (le_max_left _ _)
  have hLQ : L≤Q := le_max_left _ _
  have hUQ : ‖U p‖≤Q := le_max_right _ _
  have hdQ : ∀ n,‖d n‖≤Q^(n+1) := fun n=>(hcoef n).trans (pow_le_pow_left₀ (by linarith) hLQ _)
  obtain ⟨f,hfc,hfo,hfg,hcont,hfs,hfe⟩ := actual_global_real_ray_of_seed d p hp b (ha.trans_le hab) g hs Q hQ
    (fun s _=>(segmentCutoff_bound b (ha.le.trans hab) (U p) s).trans hUQ) hdQ hdOdd
  have hf : ActualGermRay c p f := ⟨hfc,hfo,hcont,⟨a,ha,fun s hs=>(hfg s (hs.2.trans hab)).trans (hseed s hs)⟩,hfs,hfe⟩
  have hEq := actual_germ_ray_unique c C q hq hc p hp f (canonicalGermRay c C q hc3 hC hq hc p) hf (canonicalGermRay_spec c C q hc3 hC hq hc p hp)
  change U p tt=canonicalGermRay c C q hc3 hC hq hc p t
  rw [←hEq,hfg t htb]
  exact (segmentCutoff_val b (ha.le.trans hab) (U p) tt).symm


theorem actual_complexBorel_disk_local_extension (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p0 : ℂ) (hp0 : diskRayGood 1 p0) :
    ∃ V : ℂ→Wiener,AnalyticAt ℂ V p0 ∧ ∀ᶠ p in nhds p0,p.im≠0→
      V p=complexBorelContinuation c C q hc3 hC hq hc p := by
  obtain ⟨V,hV,he⟩ := canonicalGermRay_disk_local_extension c C q hc3 hC hq hc p0 hp0
  have hi : AnalyticAt ℂ (fun p:ℂ=>p⁻¹) p0 := analyticAt_id.inv hp0.1
  refine ⟨fun p=>p⁻¹ • V p,hi.smul hV,?_⟩
  filter_upwards [he] with p hp
  intro hnr
  simp [complexBorelContinuation,hnr,hp hnr]

end KGActual
#print axioms KGActual.actual_complexBorel_disk_local_extension
