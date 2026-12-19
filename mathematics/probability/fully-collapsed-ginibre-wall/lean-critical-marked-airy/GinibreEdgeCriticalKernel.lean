import GinibreEdgeCriticalStrong
import GinibreEdgeKernelLimit

open NormedSpace MeasureTheory Filter Set
open scoped ENNReal Topology Real SchwartzMap ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2000000

theorem edgeCritical_chart_GramInverse(n : ℕ) (a : ℝ) (f : BulkL2) :
    Ring.inverse (edgeGram n a) (edgeChartUnitary n f) =
      edgeChartUnitary n (Ring.inverse (bulkFiniteGram (bulkN n) (bulkN_pos n)
        (Real.sqrt 2) 2 (by norm_num) a) f) := by
  let U := edgeChartUnitary n
  let G := bulkFiniteGram (bulkN n) (bulkN_pos n) (Real.sqrt 2) 2 (by norm_num) a
  let M := edgeGram n a
  let c := bulkPositiveBound a 2
  have hc : 0 < c := Real.exp_pos _
  have hG : IsUnit G := bulkCoercive_isUnit G c hc (by
    intro g
    apply bulkFiniteGram_coercive _ _ _ _ (by norm_num)
    unfold bulkN
    have hh : 0 ≤ (n:ℝ) := by positivity
    linarith)
  have hM : IsUnit M := bulkCoercive_isUnit M c hc (edgeGram_coercive_all n a)
  have hid : M (U (Ring.inverse G f)) = U f := by
    rw [show M (U (Ring.inverse G f)) = U (G (Ring.inverse G f)) from
      edgeChartUnitary_Gram_all n a (Ring.inverse G f),
      ← ContinuousLinearMap.mul_apply, Ring.mul_inverse_cancel G hG, ContinuousLinearMap.one_apply]
  change Ring.inverse M (U f) = _
  rw [← hid, ← ContinuousLinearMap.mul_apply, Ring.inverse_mul_cancel M hM, ContinuousLinearMap.one_apply]

theorem edgeCritical_kernel_actual_scaled(n : ℕ) (a u v s w : ℝ) :
    edgeKernelFinite n a u v s w =
      (edgeScale n : ℂ) * bulkKernelFinite n (Real.sqrt 2) a u (edgeScale n*v) s (edgeScale n*w) := by
  unfold edgeKernelFinite bulkKernelFinite
  simp only [edgeRawEval_chart_identity,map_smul,edgeChartUnitary_translationStar,edgeCritical_chart_GramInverse n a,
    inner_smul_left,inner_smul_right,LinearIsometryEquiv.inner_map_map]
  have hc : starRingEnd ℂ (Real.sqrt (edgeScale n) : ℂ) = (Real.sqrt (edgeScale n) : ℂ) := Complex.conj_ofReal _
  rw [hc]
  have hh : (Real.sqrt (edgeScale n) : ℂ) * (Real.sqrt (edgeScale n) : ℂ) = (edgeScale n : ℂ) := by
    exact_mod_cast (show √(edgeScale n) * √(edgeScale n) = edgeScale n by
      rw [← sq, Real.sq_sqrt (edgeScale_pos n).le])
  unfold bulkFiniteEval
  rw [show ∀ a b c x : ℂ, a*(b*(c*x))=a*x*(b*c) by intros; ring,hh]
  ring

private lemma edgeCritical_rawEval_fixed(n : ℕ) (v : ℝ) :
    edgeProjector n (edgeRawEval n v) = edgeRawEval n v := by
  let B := edgePhysicalBasis n
  apply B.repr.injective
  ext j
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,edgeProjection_coeff,
    edgeRawEval_basis]
  split_ifs <;> rfl

private theorem edgeCritical_rawEval_limit_range (P : BulkEnd) (K : ℝ → ℝ → ℂ) (H : EdgeHermiteInput P K)
    (v : ℝ) (E : BulkL2) (hE : Tendsto (fun n => edgeRawEval n v) atTop (𝓝 E)) :
    P E = E := by
  have h := bulkStrongProjection_apply_moving edgeProjector P
    (fun n f => bulkDefFiniteCutoff_contracts _ _ _ _ _) H.strongProjection _ _ hE
  simp_rw [edgeCritical_rawEval_fixed] at h
  exact tendsto_nhds_unique h hE

theorem edgeCritical_actual_marked_kernel_pointwise(P : BulkEnd) (K : ℝ → ℝ → ℂ) (H : EdgeHermiteInput P K)
    (hcut : EdgeCriticalDenseness P) (u v s w : ℝ) :
    Tendsto (fun n => edgeKernelFinite n (Real.sqrt 2) u v s w) atTop (𝓝 (edgeMarkedKernel K (Real.sqrt 2) u v s w)) := by
  let a := Real.sqrt 2
  obtain ⟨E,hE⟩ := edgeRawEval_strong P K H v
  obtain ⟨F,hF⟩ := edgeRawEval_strong P K H w
  have hK : ⟪E,F⟫_ℂ = K v w := by
    have h : Tendsto (fun n => ⟪edgeRawEval n v,edgeRawEval n w⟫_ℂ) atTop (𝓝 ⟪E,F⟫_ℂ) :=
      hE.inner hF
    simp_rw [edgeRawEval_inner] at h
    let S : Set (ℝ × ℝ) := {(v,w)}
    have hU : TendstoUniformlyOn (fun n (p : ℝ × ℝ) => edgeProjectionKernel n p.1 p.2)
        (fun p => K p.1 p.2) (atTop : Filter ℕ) S :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_singleton (x := (v,w)))).mp
        H.localKernel.tendstoLocallyUniformlyOn
    have hPoint : Tendsto (fun n => edgeProjectionKernel n v w) (atTop : Filter ℕ) (𝓝 (K v w)) := by
      refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU ε hε] with n hn
      rw [dist_comm]
      exact hn (v,w) (by simp [S])
    exact tendsto_nhds_unique h hPoint
  let E' := Complex.exp (((Real.sqrt 2*u : ℝ):ℂ)*Complex.I) • E
  let F' := Complex.exp (((Real.sqrt 2*s : ℝ):ℂ)*Complex.I) • F
  have hL := edgeTranslationStar_eval_tendsto P K H u v E hE
  have hR := edgeTranslationStar_eval_tendsto P K H s w F hF
  let c := bulkPositiveBound a 2
  have hc : 0 < c := Real.exp_pos _
  have h0 : Tendsto (fun n => Ring.inverse (edgeGram n a)
      (edgeTranslationStar n s (edgeRawEval n w)-F')) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => bulkCoercive_inverse_bound _ _ hc
      (edgeGram_coercive_all n a) _)
    simpa [F'] using ((hR.sub (tendsto_const_nhds (x := F'))).norm).const_mul c⁻¹
  have hFr : P F' = F' := by
    unfold F'
    rw [map_smul,edgeCritical_rawEval_limit_range P K H w F hF]
  have hY : Tendsto (fun n => Ring.inverse (edgeGram n a) (edgeTranslationStar n s (edgeRawEval n w)))
      atTop (𝓝 ((2*a) • F')) := by
    have hS : Tendsto (fun n => Ring.inverse (edgeGram n a) F') atTop (𝓝 ((2*a) • F')) :=
      edgeCritical_inverse_strong P H.selfAdjoint H.strongProjection hcut F' hFr
    simpa [map_sub] using h0.add hS
  have hI : Tendsto (fun n : ℕ => (bulkN n)⁻¹) atTop (𝓝 0) := by
    unfold bulkN
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hfac (z : ℝ) : Tendsto (fun n => bulkFactor n a z) atTop (𝓝 (Real.exp (-a*z))) := by
    unfold bulkFactor
    simp_rw [show ∀ n : ℕ, z^2/(2*bulkN n) = (z^2/2)*(bulkN n)⁻¹ by intro n; ring]
    simpa using ((tendsto_const_nhds (x := -a*z)).sub (hI.const_mul (z^2/2))).rexp
  have h : Tendsto (fun n => edgeKernelFinite n a u v s w) atTop
      (𝓝 (((Real.exp (-a*u)*Real.exp (-a*s) : ℝ):ℂ)*⟪E',(2*a) • F'⟫_ℂ)) :=
    ((Complex.continuous_ofReal.tendsto _).comp ((hfac u).mul (hfac s))).mul (hL.inner hY)
  convert h using 2
  rw [show (2*a) • F' = (((2*a : ℝ):ℂ)) • F' from (IsScalarTower.algebraMap_smul ℂ _ _).symm]
  unfold E' F' edgeMarkedKernel
  rw [inner_smul_left,inner_smul_right,inner_smul_right,hK]
  push_cast
  have hh : (starRingEnd ℂ) (Complex.exp ((↑(Real.sqrt 2) * ↑u)*Complex.I)) =
      Complex.exp (-(↑(Real.sqrt 2)*↑u)*Complex.I) := by
    rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  rw [hh]
  have hph : Complex.exp (-(↑(Real.sqrt 2)*↑u)*Complex.I) *
        Complex.exp ((↑(Real.sqrt 2)*↑s)*Complex.I) =
      Complex.exp (-(↑(Real.sqrt 2)*(↑u-↑s))*Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hrad : -(a:ℂ)*(↑u+↑s) = -(a:ℂ)*↑u + -(a:ℂ)*↑s := by ring
  rw [hrad,Complex.exp_add]
  linear_combination -(2*(a:ℂ))*Complex.exp (-(a:ℂ)*↑u)*Complex.exp (-(a:ℂ)*↑s)*(K v w)*hph

#print axioms edgeCritical_actual_marked_kernel_pointwise
end
end GinibreWall
