import KleinGordonGlobalRayUnique
import KleinGordonTransverseFiniteIteration

open scoped ENNReal NNReal
open Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

def ActualGermRay (c : ℕ→ℂ) (p : ℂ) (f : ℝ→Wiener) : Prop :=
  Causal f ∧ RayOdd f ∧ ContinuousOn f (Ici 0) ∧
  (∃ a : ℝ,0<a ∧ ∀ t∈Icc 0 a, f t=p • (actualWienerSeries c).sum ((t:ℂ)*p)) ∧
  (∀ t : ℝ,0≤t→Summable (fun n=>‖shiftedOddCoefficient c n • rayFold f (n+3) t‖)) ∧
  ∀ t : ℝ,0≤t→∀ n:ℤ,((p*(t:ℂ))^2-((n:ℂ)^2-1))*f t n=rayNonlinear (shiftedOddCoefficient c) f t n

theorem exists_actual_germ_ray (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3) (hC : 0≤C) (hq : 0≤q)
    (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p : ℂ) (hp : p.im≠0) :
    ∃ f,ActualGermRay c p f := by
  obtain ⟨a,ha,f,hfc,hfo,hcont,hseed,hs,hmode⟩ := actual_holomorphic_germ_global_real_ray c C q hc3 hC hq hc p hp
  exact ⟨f,hfc,hfo,hcont,⟨a,ha,hseed⟩,hs,hmode⟩

noncomputable def canonicalGermRay (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3) (hC : 0≤C) (hq : 0≤q)
    (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p : ℂ) : ℝ→Wiener :=
  if hp : p.im≠0 then Classical.choose (exists_actual_germ_ray c C q hc3 hC hq hc p hp) else 0

theorem canonicalGermRay_spec (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3) (hC : 0≤C) (hq : 0≤q)
    (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p : ℂ) (hp : p.im≠0) :
    ActualGermRay c p (canonicalGermRay c C q hc3 hC hq hc p) := by
  rw [canonicalGermRay,dif_pos hp]
  exact Classical.choose_spec _

theorem actual_germ_ray_unique (c : ℕ→ℂ) (C q : ℝ) (hq : 0≤q)
    (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p : ℂ) (hp : p.im≠0)
    (f g : ℝ→Wiener) (hf : ActualGermRay c p f) (hg : ActualGermRay c p g) : f=g := by
  obtain ⟨hfC,hfO,hfcont,⟨a,ha,hfa⟩,hfs,hfe⟩ := hf
  obtain ⟨hgC,hgO,hgcont,⟨b,hb,hgb⟩,hgs,hge⟩ := hg
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  let a0 := min a b
  have ha0 : 0<a0 := lt_min ha hb
  have he : AgreeThrough f g a0 := by
    intro t ht
    by_cases ht0 : t<0
    · rw [hfC t ht0,hgC t ht0]
    · have htn : 0≤t := le_of_not_gt ht0
      rw [hfa t ⟨htn,ht.trans (min_le_left _ _)⟩,hgb t ⟨htn,ht.trans (min_le_right _ _)⟩]
  exact actual_global_ray_unique (shiftedOddCoefficient c) p hp a0 ha0 f g hfC hgC hfO hgO hfcont hgcont hfe hge he L hL hcoef

/-- The uniquely determined germ continuation, at any fixed finite
real ray parameter, depends holomorphically on the direction on the
nonreal domain. The analytic local histories and global ray solutions
are identified by the actual nonlinear uniqueness theorem. -/
theorem canonicalGermRay_analyticAt (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3) (hC : 0≤C) (hq : 0≤q)
    (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p0 : ℂ) (hp0 : p0.im≠0) (t : ℝ) (ht : 0≤t) :
    AnalyticAt ℂ (fun p=>canonicalGermRay c C q hc3 hC hq hc p t) p0 := by
  obtain ⟨a,b,ha,hab,htb,U,hU,hState⟩ := actual_transverse_history_to_any_time c C q hc3 hC hq hc p0 hp0 t
  let tt : Icc 0 b := ⟨t,ht,htb⟩
  have hA : AnalyticAt ℂ (fun p=>U p tt) p0 :=
    AnalyticAt.comp (g:=fun v:HistorySpace b=>v tt) (f:=U) (x:=p0) (ContinuousLinearMap.analyticAt (𝕜:=ℂ) (E:=HistorySpace b) (F:=Wiener) (ContinuousMap.evalCLM ℂ tt) (U p0)) hU
  apply hA.congr
  have hnr : ∀ᶠ p in nhds p0,p.im≠0 := Complex.continuous_im.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hp0)
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  let d := shiftedOddCoefficient c
  have hdOdd : ∀ n,¬Odd (n+3)→d n=0 := fun n hn=>if_neg hn
  filter_upwards [hState,hnr] with p hpState hp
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
  rw [←hEq,hfg t htb]
  exact (segmentCutoff_val b (ha.le.trans hab) (U p) tt).symm

end KGActual
#print axioms KGActual.actual_germ_ray_unique
#print axioms KGActual.canonicalGermRay_analyticAt
