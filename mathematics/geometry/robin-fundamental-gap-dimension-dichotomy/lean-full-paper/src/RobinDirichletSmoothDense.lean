import RobinDirichletApproxStrong
import RobinWeakH1Lift
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1200000
theorem dirichlet_approx_partial (K : CenteredRegion dim) (hd : 0<dim) (A : DirichletApproxData K)
    (u : H1 K.region) (hT : H1Trace K u=0) (i : Fin dim) (n : ℕ) (z : Point dim) :
    bulkPartial i (dirichletApproxFun K A (H1Mass K.region u) n) z =
      dirichletScale n*dirichletApproxFun K A (partialMap K.region.carrier i u.val) n z := by
  unfold dirichletApproxFun
  rw [dilation_partial ((robin_mollFun_smooth K.region _ _ (H1Mass K.region u)).of_le (by norm_num))]
  exact congrArg (dirichletScale n*·) (dirichlet_global_mollify_partial K hd u hT i _ _)
theorem dirichlet_weak_H10_smooth_dense (K : CenteredRegion dim) (hd : 0<dim) (u : H1 K.region)
    (hT : H1Trace K u=0) :
    ∃ f : ℕ→Point dim→ℝ, ∃ hf : ∀ n,ContDiff ℝ 1 (f n),
      (∀ n,HasCompactSupport (f n) ∧ tsupport (f n)⊆K.region.carrier) ∧
      Tendsto (fun n=>H1SmoothValue K.region (f n) (hf n)) atTop (𝓝 u) := by
  let A:=dirichletApproxData K
  let f:=dirichletApproxFun K A (H1Mass K.region u)
  have hf n : ContDiff ℝ 1 (f n):=(dirichlet_approx_smooth K A _ n).of_le (by norm_num)
  refine ⟨f,hf,dirichlet_approx_support K A _,?_⟩
  let F (n : ℕ):=(cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet (hf n).continuous).toLp (f n)
  let g (i : Fin dim) (n : ℕ):=dirichletApproxFun K A (partialMap K.region.carrier i u.val) n
  let G (i : Fin dim) (n : ℕ):=(cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet
    (dirichlet_approx_smooth K A _ n).continuous).toLp (g i n)
  have hF : Tendsto F atTop (𝓝 (H1Mass K.region u)):=dirichlet_approx_L2 K A _
  have hG (i : Fin dim) : Tendsto (G i) atTop (𝓝 (partialMap K.region.carrier i u.val)):=dirichlet_approx_L2 K A _
  have hGG (i : Fin dim) : Tendsto (fun n=>dirichletScale n • G i n) atTop (𝓝 (partialMap K.region.carrier i u.val)) := by
    simpa only [one_smul] using dirichlet_scale_tendsto.smul (hG i)
  have HT:=graphTuple_tendsto K.region hF hGG
  have hEq (n : ℕ) : graphTuple K.region (F n) (fun i=>dirichletScale n•G i n)=(H1SmoothValue K.region (f n) (hf n)).val := by
    symm
    apply bulkGraph_ext
    · rfl
    · intro i
      change partialMap K.region.carrier i (regionJet K.region (f n) (hf n))=dirichletScale n•G i n
      rw [regionJet_partial]
      unfold G
      rw [←MemLp.toLp_const_smul]
      apply MemLp.toLp_congr
      exact ae_of_all _ fun z=>dirichlet_approx_partial K hd A u hT i n z
  have hU : graphTuple K.region (H1Mass K.region u) (fun i=>partialMap K.region.carrier i u.val)=u.val := by
    apply bulkGraph_ext
    · rfl
    · intro i; rfl
  rw [hU] at HT
  apply tendsto_subtype_rng.mpr
  exact HT.congr' (Eventually.of_forall hEq)
#print axioms dirichlet_approx_partial
#print axioms dirichlet_weak_H10_smooth_dense
end RobinFull
