import RobinSolidShapeContinuity
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 1000000
def constantBulk (K : Region dim) : BulkL2 K.carrier := (memLp_const (1:ℝ)).toLp (fun _=>1)
def constantSubspace (K : Region dim) : Submodule ℝ (BulkL2 K.carrier) :=
  Submodule.span ℝ {constantBulk K}
theorem constant_subspace_closed (K : Region dim) : IsClosed (constantSubspace K : Set (BulkL2 K.carrier)) := by
  unfold constantSubspace
  exact Submodule.closed_of_finiteDimensional _

theorem smooth_zero_gradient_constant (K : Region dim) {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f)
    (h : ∀ z∈K.carrier,∀ i : Fin dim,bulkPartial i f z=0) :
    massMap K.carrier (H1SmoothValue K f hf).val∈constantSubspace K := by
  obtain ⟨c,hc⟩ := K.nonempty
  have hd : ∀ z∈K.carrier,fderiv ℝ f z=0 := by
    intro z hz
    have HH : (fderiv ℝ f z).toLinearMap = (0 : Point dim→ₗ[ℝ]ℝ) := by
      apply (EuclideanSpace.basisFun (Fin dim) ℝ).toBasis.ext
      intro i
      change fderiv ℝ f z ((EuclideanSpace.basisFun (Fin dim) ℝ) i)=0
      rw [EuclideanSpace.basisFun_apply]
      exact h z hz i
    ext x
    exact DFunLike.congr_fun HH x
  have he (z : Point dim) (hz : z∈K.carrier) : f z=f c :=
    K.open_carrier.is_const_of_fderiv_eq_zero K.convex.isPreconnected (hf.differentiable (by norm_num)).differentiableOn hd hz hc
  have H : massMap K.carrier (H1SmoothValue K f hf).val=f c•constantBulk K := by
    apply Lp.ext
    filter_upwards [(cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet hf.continuous).coeFn_toLp,
      (memLp_const (1:ℝ) : MemLp (fun _ : Point dim=>1:Point dim→ℝ) 2 (BulkMeasure K.carrier)).coeFn_toLp,
      Lp.coeFn_smul (f c) (constantBulk K),ae_restrict_mem (μ:=volume) K.open_carrier.measurableSet] with z hz h1 h2 hK
    change (massMap K.carrier (regionJet K f hf)) z=(f c•constantBulk K) z
    rw [regionJet_mass,hz,h2]
    change f z=f c*((constantBulk K) z)
    change (constantBulk K) z=1 at h1
    rw [h1,mul_one,he z hK]
  rw [H]
  exact (constantSubspace K).smul_mem _ (Submodule.subset_span (by simp))
#print axioms constant_subspace_closed
#print axioms smooth_zero_gradient_constant
end RobinFull
