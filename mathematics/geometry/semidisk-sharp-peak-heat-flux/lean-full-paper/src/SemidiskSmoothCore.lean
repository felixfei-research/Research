import SemidiskGroundExistence
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem actualGradient_add {f g:Point→ℝ} (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) (z:Point) :
    actualGradient (f+g) z=actualGradient f z+actualGradient g z := by
  unfold actualGradient
  rw [fderiv_add (hf.differentiable (by simp)).differentiableAt (hg.differentiable (by simp)).differentiableAt]
  ext i
  fin_cases i <;> rfl

theorem actualGradient_smul (c:ℝ) {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (z:Point) :
    actualGradient (c • f) z=c • actualGradient f z := by
  unfold actualGradient
  rw [fderiv_const_smul (hf.differentiable (by simp)).differentiableAt]
  ext i
  fin_cases i <;> rfl

def smoothCore (Ω:Set Point) : Submodule ℝ GradGraph where
  carrier:=physicalDirCore Ω
  zero_mem' := by
    refine ⟨0,contDiff_const,(by simp [HasCompactSupport,tsupport]),?_,Lp.coeFn_zero ℝ 2 _,?_⟩
    · simp [tsupport]
    · have H : actualGradient (0:Point→ℝ)=0 := by funext z; ext i; fin_cases i <;> simp [actualGradient]
      rw [H];exact Lp.coeFn_zero _ 2 _
  add_mem' := by
    rintro u v ⟨f,hf,hfc,hfs,hfm,hfg⟩ ⟨g,hg,hgc,hgs,hgm,hgg⟩
    refine ⟨f+g,hf.add hg,hfc.add hgc,tsupport_add.trans (union_subset hfs hgs),?_,?_⟩
    · filter_upwards [Lp.coeFn_add u.1 v.1,hfm,hgm] with z hz h1 h2
      change (u.1+v.1) z=(f+g) z
      rw [hz];change u.1 z+v.1 z=f z+g z;rw [h1,h2]
    · filter_upwards [Lp.coeFn_add u.2 v.2,hfg,hgg] with z hz h1 h2
      change (u.2+v.2) z=actualGradient (f+g) z
      rw [hz,actualGradient_add hf hg];change u.2 z+v.2 z=actualGradient f z+actualGradient g z;rw [h1,h2]
  smul_mem' := by
    rintro c u ⟨f,hf,hfc,hfs,hfm,hfg⟩
    have hS : Function.support (c • f)⊆Function.support f := by intro z hz; by_contra hh; exact hz (by simp [Function.notMem_support.mp hh])
    have hsub : tsupport (c • f)⊆tsupport f := closure_mono hS
    refine ⟨c • f,hf.const_smul c,hfc.mono hS,hsub.trans hfs,?_,?_⟩
    · filter_upwards [Lp.coeFn_smul c u.1,hfm] with z hz h1
      change (c • u.1) z=(c • f) z
      rw [hz];change c • u.1 z=c • f z;rw [h1]
    · filter_upwards [Lp.coeFn_smul c u.2,hfg] with z hz h1
      change (c • u.2) z=actualGradient (c • f) z
      rw [hz,actualGradient_smul c hf];change c • u.2 z=c • actualGradient f z;rw [h1]

theorem smoothCore_closure (Ω:Set Point) : endoDirichletGraph Ω=(smoothCore Ω).topologicalClosure := by
  unfold endoDirichletGraph completedGraph
  rw [show physicalDirCore Ω = (smoothCore Ω:Set GradGraph) from rfl,Submodule.span_eq]

theorem smoothGraph_dense (Ω:Set Point) (u:H10 Ω) :
    ∃ f : ℕ→Point→ℝ, ∃ hf : ∀ n,ContDiff ℝ ∞ (f n), ∃ hc : ∀ n,HasCompactSupport (f n),
    ∃ hs : ∀ n,tsupport (f n)⊆Ω,
    Tendsto (fun n=>smoothGraph (f n) (hf n) (hc n) (hs n)) atTop (𝓝 u) := by
  have hu : graphToProduct Ω u∈(smoothCore Ω).topologicalClosure := by rw [←smoothCore_closure]; exact u.property
  obtain ⟨x,hx,hl⟩:=mem_closure_iff_seq_limit.mp hu
  choose f hf hc hs hm hg using hx
  let v:ℕ→H10 Ω := fun n=>smoothGraph (f n) (hf n) (hc n) (hs n)
  have hv (n:ℕ) : graphToProduct Ω (v n)=x n := by
    apply Prod.ext
    · exact Lp.ext ((smoothGraph_ae (f n) (hf n) (hc n) (hs n)).1.trans (hm n).symm)
    · exact Lp.ext ((smoothGraph_ae (f n) (hf n) (hc n) (hs n)).2.trans (hg n).symm)
  refine ⟨f,hf,hc,hs,?_⟩
  have hL : Tendsto (fun n=>WithLp.toLp 2 (x n)) atTop (𝓝 u.val) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ PlaneMass PlaneGrad).symm.continuous.continuousAt.tendsto.comp hl)
  rw [tendsto_subtype_rng]
  exact hL.congr (fun n=>by rw [←hv n];rfl)

#print axioms actualGradient_add
#print axioms actualGradient_smul
#print axioms smoothCore_closure
#print axioms smoothGraph_dense
end SemidiskPhysical
