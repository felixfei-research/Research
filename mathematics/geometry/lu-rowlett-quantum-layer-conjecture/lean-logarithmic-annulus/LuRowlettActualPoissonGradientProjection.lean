import LuRowlettActualTestGradientSpace
import Mathlib.Analysis.InnerProductSpace.ProdL2
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology InnerProductSpace
namespace LuRowlettLogPotential
noncomputable section

def closedAnnularTestGradients : Submodule ℝ AnnularGradientL2 := annularTestGradients.topologicalClosure

instance closedAnnularGradientComplete : CompleteSpace closedAnnularTestGradients := by
  letI : IsClosed (closedAnnularTestGradients:Set AnnularGradientL2) := Submodule.isClosed_topologicalClosure _
  exact IsClosed.completeSpace_coe

def poissonGradientCorrection (v:AnnularGradientL2) : AnnularGradientL2 :=
  closedAnnularTestGradients.starProjection v

theorem actualGradBoundClosed (v:AnnularGradientL2) (ε:ℝ)
    (h:∀ T:AnnularSmoothTest,|⟪v,T.grad⟫_ℝ|≤ε*‖T.grad‖) :
    ∀ w∈closedAnnularTestGradients,|⟪v,w⟫_ℝ|≤ε*‖w‖ := by
  let S:Set AnnularGradientL2 := {w| |⟪v,w⟫_ℝ|≤ε*‖w‖}
  have hS:IsClosed S:=isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul continuous_norm)
  have hsub:(annularTestGradients:Set AnnularGradientL2)⊆S:=by
    rintro w ⟨T,rfl⟩; exact h T
  have hcl:closure (annularTestGradients:Set AnnularGradientL2)⊆S:=hS.closure_subset_iff.2 hsub
  intro w hw
  exact hcl (by simpa [closedAnnularTestGradients,Submodule.topologicalClosure_coe] using hw)

theorem poissonCorrectionOrthogonality (v:AnnularGradientL2) :
    ∀ T:AnnularSmoothTest,⟪v-poissonGradientCorrection v,T.grad⟫_ℝ=0 := by
  intro T
  have h:=Submodule.sub_starProjection_mem_orthogonal (K:=closedAnnularTestGradients) v
  apply (Submodule.mem_orthogonal' _ _).1 h
  exact Submodule.le_topologicalClosure _ ⟨T,rfl⟩

theorem poissonCorrectionNormBound (v:AnnularGradientL2) (ε:ℝ) (hε:0≤ε)
    (h:∀ T:AnnularSmoothTest,|⟪v,T.grad⟫_ℝ|≤ε*‖T.grad‖) :
    ‖poissonGradientCorrection v‖≤ε := by
  let W:=poissonGradientCorrection v
  have hw:W∈closedAnnularTestGradients:=Submodule.orthogonalProjectionFn_mem v
  have horth:=Submodule.sub_starProjection_mem_orthogonal (K:=closedAnnularTestGradients) v
  have hz:⟪v-W,W⟫_ℝ=0:=(Submodule.mem_orthogonal' _ _).1 horth W hw
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at hz
  have hb:=actualGradBoundClosed v ε h W hw
  have hh:‖W‖^2≤ε*‖W‖:=by linarith [le_abs_self ⟪v,W⟫_ℝ]
  change ‖W‖≤ε
  by_contra! hne
  have hn:0<‖W‖:=hε.trans_lt hne
  nlinarith only [mul_lt_mul_of_pos_right hne hn,hh]

/-- Actual annular test-gradient Poisson projection. A bound in the paper's
full H¹ test norm is converted to the Dirichlet gradient norm by the native
Poincare estimate, then extended to the actual closed test-gradient submodule. -/
theorem actualPoissonGradientVanishing {ι:Type*} {l:Filter ι} (V:ι→AnnularGradientL2)
    (h:∀ ε>0,∀ᶠ i in l,∀ T:AnnularSmoothTest,
      |⟪V i,T.grad⟫_ℝ|≤ε*Real.sqrt T.energy) :
    Tendsto (fun i=>poissonGradientCorrection (V i)) l (𝓝 0) ∧
    (∀ i (T:AnnularSmoothTest),⟪V i-poissonGradientCorrection (V i),T.grad⟫_ℝ=0) := by
  refine ⟨?_,fun i T=>poissonCorrectionOrthogonality (V i) T⟩
  rw [tendsto_zero_iff_norm_tendsto_zero,Metric.tendsto_nhds]
  intro ε hε
  let c:=Real.sqrt 17
  have hc:0<c:=Real.sqrt_pos.2 (by norm_num)
  filter_upwards [h (ε/(2*c)) (by positivity)] with i hi
  have hgrad:∀ T:AnnularSmoothTest,|⟪V i,T.grad⟫_ℝ|≤(ε/2)*‖T.grad‖:=by
    intro T
    have hs:=Real.sqrt_le_sqrt T.energyGradBound
    rw [Real.sqrt_mul (by norm_num : 0≤(17:ℝ)),Real.sqrt_sq (norm_nonneg _)] at hs
    calc
      _≤ε/(2*c)*Real.sqrt T.energy:=hi T
      _≤ε/(2*c)*(c*‖T.grad‖):=mul_le_mul_of_nonneg_left hs (by positivity)
      _=_:=by field_simp [hc.ne']
  have hb:=poissonCorrectionNormBound (V i) (ε/2) (by positivity) hgrad
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]; linarith

#print axioms actualPoissonGradientVanishing
end
end LuRowlettLogPotential
