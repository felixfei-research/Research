import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! BKN with position-only rim data. This checks (i) the boundary
cancellation that eliminates the normal derivative and (ii) the final
Gauss-image obstruction for a true immersion. The smoothing/commutator
estimates, covariant divergence identity, source-to-center estimate,
and the smooth Gauss-map area formula are not reconstructed here. -/
namespace BKNPositionOnly
open MeasureTheory Set Metric
open scoped InnerProductSpace MeasureTheory Topology ENNReal

abbrev DiskSpace := EuclideanSpace ℝ (Fin 2)
abbrev Ambient := EuclideanSpace ℝ (Fin 3)

private lemma unit_normals_parallel
    (L : DiskSpace →L[ℝ] Ambient) (hL : Function.Injective L)
    (n e : Ambient) (hn : ‖n‖=1) (he : ‖e‖=1)
    (hnL : ∀ w, ⟪n,L w⟫_ℝ=0) (heL : ∀ w, ⟪e,L w⟫_ℝ=0) :
    e=n ∨ e=-n := by
  let K := LinearMap.range L.toLinearMap
  have hr : Module.finrank ℝ K = 2 := by
    change Module.finrank ℝ (LinearMap.range L.toLinearMap)=2
    rw [LinearMap.finrank_range_of_inj hL]
    exact finrank_euclideanSpace_fin
  have hr' : Module.finrank ℝ Kᗮ=1 := by
    have hh := K.finrank_add_finrank_orthogonal
    rw [hr, finrank_euclideanSpace_fin] at hh
    omega
  have hnK : n ∈ Kᗮ := (K.mem_orthogonal' n).2 (by
    intro z hz
    obtain ⟨w,rfl⟩ := hz
    exact hnL w)
  have heK : e ∈ Kᗮ := (K.mem_orthogonal' e).2 (by
    intro z hz
    obtain ⟨w,rfl⟩ := hz
    exact heL w)
  have hnn : n ≠ 0 := by
    intro h; rw [h,norm_zero] at hn; norm_num at hn
  have hnsub : Submodule.span ℝ {n} ≤ Kᗮ := by
    apply Submodule.span_le.mpr
    intro z hz
    have hze : z=n := Set.mem_singleton_iff.mp hz
    simpa only [hze] using hnK
  have hs : Submodule.span ℝ {n} = Kᗮ :=
    Submodule.eq_of_le_of_finrank_le hnsub (by rw [hr', finrank_span_singleton hnn])
  rw [← hs] at heK
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp heK
  have hh : |c|=1 := by
    rw [← hc,norm_smul,hn,mul_one,Real.norm_eq_abs] at he
    exact he
  by_cases hc0 : 0 ≤ c
  · rw [abs_of_nonneg hc0] at hh
    left
    rw [← hc,hh,one_smul]
  · rw [abs_of_neg (lt_of_not_ge hc0)] at hh
    have hne : c=-1 := by linarith
    right
    rw [← hc,hne,neg_one_smul]

/-- Genuine height minima on a disk with position-only boundary
separation generate a cap covered by the two signs of the Gauss image.
The minimum, the rank-two normal line and the signs are all derived. -/
theorem signed_gauss_cap_cover
    (R : ℝ) (hR : 0<R) (v N : DiskSpace → Ambient)
    (D : DiskSpace → DiskSpace →L[ℝ] Ambient) (cap : Set Ambient)
    (hv : ContinuousOn v (closedBall 0 R))
    (hD : ∀ x ∈ ball (0:DiskSpace) R, HasFDerivAt v (D x) x)
    (hImm : ∀ x ∈ ball (0:DiskSpace) R, Function.Injective (D x))
    (hNnorm : ∀ x ∈ ball (0:DiskSpace) R, ‖N x‖=1)
    (hNperp : ∀ x ∈ ball (0:DiskSpace) R, ∀ w, ⟪N x,D x w⟫_ℝ=0)
    (hUnit : ∀ e ∈ cap, ‖e‖=1)
    (hRim : ∀ e ∈ cap, ∀ x ∈ sphere (0:DiskSpace) R, ⟪e,v 0⟫_ℝ < ⟪e,v x⟫_ℝ) :
    cap ⊆ (N '' ball 0 R) ∪ ((fun z : Ambient => -z) '' (N '' ball 0 R)) := by
  intro e he
  let f := fun x : DiskSpace => ⟪e,v x⟫_ℝ
  have hf : ContinuousOn f (closedBall 0 R) :=
    continuous_const.continuousOn.inner hv
  have h0 : (0:DiskSpace) ∈ closedBall 0 R :=
    mem_closedBall_self hR.le
  obtain ⟨y,hy,hymin⟩ := (isCompact_closedBall (0:DiskSpace) R).exists_isMinOn ⟨0,h0⟩ hf
  have hmin0 : f y ≤ f 0 := hymin h0
  have hyint : y ∈ ball (0:DiskSpace) R := by
    by_contra hnot
    have hnot' : ¬dist y (0:DiskSpace) < R := fun hh => hnot (mem_ball.mpr hh)
    have hs : y ∈ sphere (0:DiskSpace) R :=
      mem_sphere.mpr (le_antisymm (mem_closedBall.mp hy) (le_of_not_gt hnot'))
    exact (not_lt_of_ge hmin0) (hRim e he y hs)
  have hloc : IsLocalMin f y := hymin.isLocalMin (closedBall_mem_nhds_of_mem hyint)
  have hdf : HasFDerivAt f ((innerSL ℝ e).comp (D y)) y := by
    simpa only [f, Function.comp_apply,innerSL_apply] using
      ((innerSL ℝ e).hasFDerivAt.comp y (hD y hyint))
  have hz : (innerSL ℝ e).comp (D y)=0 := hloc.hasFDerivAt_eq_zero hdf
  have hz' : ∀ w, ⟪e,D y w⟫_ℝ=0 := by
    intro w
    simpa only [ContinuousLinearMap.comp_apply,innerSL_apply,ContinuousLinearMap.zero_apply] using
      (congrArg (fun a : DiskSpace →L[ℝ] ℝ => a w) hz)
  rcases unit_normals_parallel (D y) (hImm y hyint) (N y) e (hNnorm y hyint)
      (hUnit e he) (hNperp y hyint) hz' with h | h
  · exact Or.inl ⟨y,hyint,h.symm⟩
  · exact Or.inr ⟨N y,⟨y,hyint,rfl⟩,h.symm⟩

/-- Non-injective image bound in the final proof. Supplied only with
the standard smooth Gauss-map area-formula estimate, the preceding
actual geometric cap-cover yields the asserted factor two. -/
theorem position_only_curvature_lower
    (R : ℝ) (hR : 0<R) (v N : DiskSpace → Ambient)
    (D : DiskSpace → DiskSpace →L[ℝ] Ambient) (cap : Set Ambient)
    (hv : ContinuousOn v (closedBall 0 R))
    (hD : ∀ x ∈ ball (0:DiskSpace) R, HasFDerivAt v (D x) x)
    (hImm : ∀ x ∈ ball (0:DiskSpace) R, Function.Injective (D x))
    (hNnorm : ∀ x ∈ ball (0:DiskSpace) R, ‖N x‖=1)
    (hNperp : ∀ x ∈ ball (0:DiskSpace) R, ∀ w, ⟪N x,D x w⟫_ℝ=0)
    (hUnit : ∀ e ∈ cap, ‖e‖=1)
    (hRim : ∀ e ∈ cap, ∀ x ∈ sphere (0:DiskSpace) R, ⟪e,v 0⟫_ℝ < ⟪e,v x⟫_ℝ)
    (curvature : ℝ≥0∞) (hArea : μH[2] (N '' ball 0 R) ≤ curvature) :
    μH[2] cap ≤ 2*curvature := by
  let S := N '' ball (0:DiskSpace) R
  have hcover := signed_gauss_cap_cover R hR v N D cap hv hD hImm hNnorm hNperp hUnit hRim
  have hanti : μH[2] ((fun z : Ambient => -z) '' S) = μH[2] S :=
    (isometry_neg : Isometry (fun z : Ambient => -z)).hausdorffMeasure_image
      (Or.inl (by norm_num : (0:ℝ) ≤ 2)) S
  calc
    μH[2] cap ≤ μH[2] (S ∪ ((fun z : Ambient => -z) '' S)) := measure_mono hcover
    _ ≤ μH[2] S + μH[2] ((fun z : Ambient => -z) '' S) := measure_union_le _ _
    _ ≤ 2*curvature := by rw [hanti,two_mul]; exact add_le_add hArea hArea

section Boundary
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The metric boundary flux (Y evaluated on the conormal and a
normal covector) is exactly the negative squared tangential part,
regardless of the unrestricted normal derivative. -/
theorem boundary_flux_tangential_only (w n : E) (a : ℝ) (hn : ‖n‖=1) :
    a*⟪w,n⟫_ℝ^2-a*‖w‖^2 = -a*‖w-⟪w,n⟫_ℝ • n‖^2 := by
  have hnn : ⟪n,n⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,hn,one_pow]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm n w, hnn]
  ring

/-- Integrated (7) boundary error controlled purely by the tangential
derivative. No bound on the normal component is used. -/
theorem position_only_boundary_error
    {A : Type*} [MeasurableSpace A] (μ : Measure A) (w n : A → E) (a : A → ℝ) (C : ℝ)
    (hn : ∀ᵐ x ∂μ, ‖n x‖=1) (ha : ∀ᵐ x ∂μ, |a x| ≤ C)
    (hf : Integrable (fun x => a x*⟪w x,n x⟫_ℝ^2-a x*‖w x‖^2) μ)
    (htan : Integrable (fun x => ‖w x-⟪w x,n x⟫_ℝ • n x‖^2) μ) :
    |∫ x, (a x*⟪w x,n x⟫_ℝ^2-a x*‖w x‖^2) ∂μ| ≤
      C*(∫ x, ‖w x-⟪w x,n x⟫_ℝ • n x‖^2 ∂μ) := by
  let tan2 : A → ℝ := fun x => ‖w x-⟪w x,n x⟫_ℝ • n x‖^2
  calc
    _ ≤ ∫ x, |a x*⟪w x,n x⟫_ℝ^2-a x*‖w x‖^2| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x, C*tan2 x ∂μ := by
      apply integral_mono_ae hf.abs (htan.const_mul C)
      filter_upwards [hn,ha] with x hnx hax
      have hnon : 0 ≤ ‖w x-⟪w x,n x⟫_ℝ • n x‖^2 := sq_nonneg _
      rw [boundary_flux_tangential_only (w x) (n x) (a x) hnx,abs_mul,abs_neg,
        abs_of_nonneg hnon]
      exact mul_le_mul_of_nonneg_right hax (sq_nonneg _)
    _ = _ := integral_const_mul C tan2
end Boundary

#print axioms BKNPositionOnly.position_only_curvature_lower
#print axioms BKNPositionOnly.position_only_boundary_error
end BKNPositionOnly
