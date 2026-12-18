import GinibreEdgeKernelFinite
import GinibreEdgeEvaluationStrong

open NormedSpace MeasureTheory Filter Set
open scoped ENNReal Topology Real SchwartzMap ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1600000

private lemma edgeRawEval_fixed (n : ℕ) (v : ℝ) :
    edgeProjector n (edgeRawEval n v) = edgeRawEval n v := by
  let B := edgePhysicalBasis n
  apply B.repr.injective
  ext j
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,edgeProjection_coeff,
    edgeRawEval_basis]
  split_ifs <;> rfl

private theorem edgeRawEval_limit_range (P : BulkEnd) (K : ℝ → ℝ → ℂ) (H : EdgeHermiteInput P K)
    (v : ℝ) (E : BulkL2) (hE : Tendsto (fun n => edgeRawEval n v) atTop (𝓝 E)) :
    P E = E := by
  have h := bulkStrongProjection_apply_moving edgeProjector P
    (fun n f => bulkDefFiniteCutoff_contracts _ _ _ _ _) H.strongProjection _ _ hE
  simp_rw [edgeRawEval_fixed] at h
  exact tendsto_nhds_unique h hE

private lemma edgeOp_exp_eigenvector (T : BulkEnd) (x : BulkL2) (z : ℂ) (h : T x = z • x) :
    NormedSpace.exp ℂ T x = Complex.exp z • x := by
  have hpow (j : ℕ) : (T^j) x = z^j • x := by
    induction j with
    | zero => simp
    | succ j hj =>
      rw [pow_succ,ContinuousLinearMap.mul_apply,h,map_smul,hj,smul_smul,pow_succ']
  rw [bulkOp_exp_eval, Complex.exp_eq_exp_ℂ, ← (NormedSpace.expSeries_div_hasSum_exp ℂ z).tsum_eq]
  have hs := (NormedSpace.expSeries_div_hasSum_exp ℂ z).summable.hasSum.smul_const x
  rw [← hs.tsum_eq]
  apply tsum_congr
  intro j
  rw [hpow,smul_smul,div_eq_mul_inv,mul_comm]

lemma edgeTranslationStar_eval_tendsto (P : BulkEnd) (K : ℝ → ℝ → ℂ) (H : EdgeHermiteInput P K)
    (u v : ℝ) (E : BulkL2) (hE : Tendsto (fun n => edgeRawEval n v) atTop (𝓝 E)) :
    Tendsto (fun n => edgeTranslationStar n u (edgeRawEval n v)) atTop
      (𝓝 (Complex.exp (((Real.sqrt 2 * u : ℝ):ℂ)*Complex.I) • E)) := by
  let U := NormedSpace.exp ℂ (((u:ℂ)*Complex.I) • (Real.sqrt 2 • P))
  have hU : Tendsto (fun n => edgeTranslationStar n u E) atTop (𝓝 (U E)) :=
    (edgeTranslation_limits P H.selfAdjoint H.strongProjection u E).2
  have h0 : Tendsto (fun n => edgeTranslationStar n u (edgeRawEval n v-E)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => edgeTranslationStar_bound n u _)
    simpa using ((hE.sub (tendsto_const_nhds (x := E))).norm).const_mul (Real.exp (|u| * Real.sqrt 2))
  have h : Tendsto (fun n => edgeTranslationStar n u (edgeRawEval n v)) atTop (𝓝 (U E)) := by
    simpa [map_sub] using h0.add hU
  have heq : U E = Complex.exp (((Real.sqrt 2 * u : ℝ):ℂ)*Complex.I) • E := by
    unfold U
    apply edgeOp_exp_eigenvector
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,edgeRawEval_limit_range P K H v E hE]
    change (u * Complex.I : ℂ) • ((Real.sqrt 2 : ℂ) • E) = _
    rw [smul_smul]
    push_cast
    congr 1
    ring
  rwa [heq] at h

def edgeMarkedKernel (K : ℝ → ℝ → ℂ) (a u v s w : ℝ) : ℂ :=
    ((2*a*Real.exp (-a*(u+s)) : ℝ):ℂ) *
      Complex.exp (-(Real.sqrt 2 * (u-s) : ℝ)*Complex.I) * K v w

theorem edge_actual_marked_kernel_pointwise (P : BulkEnd) (K : ℝ → ℝ → ℂ) (H : EdgeHermiteInput P K)
    (a u v s w : ℝ) (ha : Real.sqrt 2 < a) :
    Tendsto (fun n => edgeKernelFinite n a u v s w) atTop (𝓝 (edgeMarkedKernel K a u v s w)) := by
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
      (edgeGram_coercive n a ha) _)
    simpa [F'] using ((hR.sub (tendsto_const_nhds (x := F'))).norm).const_mul c⁻¹
  have hY : Tendsto (fun n => Ring.inverse (edgeGram n a) (edgeTranslationStar n s (edgeRawEval n w)))
      atTop (𝓝 ((2*a) • F')) := by
    simpa [map_sub] using h0.add (edgeGramInverse_strong P H.selfAdjoint H.strongProjection a ha F')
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

#print axioms edge_actual_marked_kernel_pointwise
end
end GinibreWall
