import GinibreEdgeCriticalWeighted

open NormedSpace MeasureTheory Filter Set
open scoped ENNReal Topology Real SchwartzMap ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2200000

lemma edgeProjection_selfadjoint (n : ℕ) : (edgeProjector n).adjoint = edgeProjector n := by
  let P := edgeProjector n
  let B := (edgePhysicalBasis n).repr
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_right ℂ
  intro f
  change ⟪P.adjoint g,f⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_left,← B.inner_map_map g (P f),
    ← B.inner_map_map (P g) f,lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  change ⟪B g j,B (P f) j⟫_ℂ = ⟪B (P g) j,B f j⟫_ℂ
  simp_rw [B,HilbertBasis.repr_apply_apply,P,edgeProjection_coeff]
  by_cases hj : j < n+1 <;> simp [hj]

private lemma edgeLower_cut_core (n : ℕ) (F : EdgeSmoothCutoff) (φ : 𝓢(ℝ, ℂ)) :
    edgeLower n (edgeCriticalCut n F.funF φ) =
      (edgeRatio n) • bulkSchwartzLp (bulkLowerCore (edgeModelN n) (edgeCenter n)
        (edgeCriticalCutSchwartz n F.funF φ)) := by
  unfold edgeLower
  simp only [ContinuousLinearMap.smul_apply]
  apply congrArg ((edgeRatio n) • ·)
  let B := (bulkPhysicalBasis (edgeModelN n) (edgeModelN_pos n) (edgeCenter n)).repr
  apply B.injective
  ext j
  change B _ j = B _ j
  unfold B
  rw [bulkFiniteLower_coeff,bulkLowerCore_coeff,← edgePhysicalBasis_eq_old,edgeCriticalCut_coeff n _ _ F.value_nonnegative_zero]
  have hcc (k : ℕ) :
      (edgePhysicalBasis n).repr (bulkSchwartzLp (edgeCriticalCutSchwartz n F.funF φ)) k =
        (F.funF (edgeShiftedEigen n k):ℂ) * (edgePhysicalBasis n).repr (bulkSchwartzLp φ) k :=
    edgeCriticalCut_coeff n _ _ F.value_nonnegative_zero k
  rw [hcc]
  simp only [edgeThreshold_iff]
  by_cases h : j+1 < n+1
  · rw [if_pos h]
  · rw [if_neg h]
    have he : 0 ≤ edgeShiftedEigen n (j+1) :=
      le_of_not_gt (fun hh => h ((edgeShiftedEigen_negative n (j+1)).mp hh))
    simp [edgeCriticalCut,F.value_nonnegative_zero _ he]

private lemma edgeSchwartzLp_map_real (c : ℝ) (g : 𝓢(ℝ, ℂ)) :
    bulkSchwartzLp (c • g) = c • bulkSchwartzLp g := by
  have eq : c • g = (c:ℂ) • g := by ext x; simp [Complex.real_smul]
  rw [eq,map_smul,← IsScalarTower.algebraMap_smul ℂ]
  rfl

private theorem edgeCritical_sum_projected (n : ℕ) (F : EdgeSmoothCutoff) (φ : 𝓢(ℝ, ℂ)) :
    edgeLower n (edgeCriticalCut n F.funF φ) + edgeRaise n (edgeCriticalCut n F.funF φ) =
      (2*Real.sqrt 2) • edgeCriticalCut n F.funF φ + (2*(edgeDen n)⁻¹) •
        edgeProjector n (bulkSchwartzLp (bulkWeightX (edgeCriticalCutSchwartz n F.funF φ))) := by
  let ψ := edgeCriticalCutSchwartz n F.funF φ
  let P := edgeProjector n
  let g := bulkSchwartzLp ψ
  let x := bulkSchwartzLp (bulkWeightX ψ)
  let d := bulkSchwartzLp (bulkD ψ)
  have hp : P g = g := edgeCriticalCut_in_band n F.funF φ F.value_nonnegative_zero
  have hL := edgeLower_cut_core n F φ
  have hR := edgeRaise_core n ψ
  change edgeLower n g + edgeRaise n g = (2*Real.sqrt 2) • g + _ • P x
  change edgeLower n g = (edgeRatio n) • bulkSchwartzLp (bulkLowerCore (edgeModelN n) (edgeCenter n) ψ) at hL
  have hpL : P (edgeLower n g) = edgeLower n g := by
    apply (edgePhysicalBasis n).repr.injective
    ext j
    -- Express membership of the lowering image through its exact output coefficients.
    have hh (k : ℕ) : (edgePhysicalBasis n).repr (edgeLower n g) k =
        (edgeRatio n:ℂ) * if k+1 < n+1 then
          (bulkWeightDown (edgeModelN n) k:ℂ) * (edgePhysicalBasis n).repr g (k+1) else 0 := by
      unfold edgeLower
      rw [ContinuousLinearMap.smul_apply,← IsScalarTower.algebraMap_smul ℂ,map_smul,
        lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,edgePhysicalBasis_eq_old,bulkFiniteLower_coeff]
      simp only [edgeThreshold_iff,edgePhysicalBasis_eq_old]
      rfl
    change (edgePhysicalBasis n).repr (P (edgeLower n g)) j =
      (edgePhysicalBasis n).repr (edgeLower n g) j
    unfold P
    rw [HilbertBasis.repr_apply_apply,edgeProjection_coeff,← HilbertBasis.repr_apply_apply]
    simp_rw [hh]
    by_cases h : j<n+1
    · rw [if_pos h]
    · rw [if_neg h,if_neg (fun h' => h (Nat.lt_of_succ_lt h')),mul_zero]
  have hh : edgeLower n g = P ((edgeRatio n) • d + Real.sqrt 2 • g + (edgeDen n)⁻¹ • x) := by
    conv_lhs => rw [← hpL,hL]
    unfold bulkLowerCore
    simp only [map_add,edgeSchwartzLp_map_real,smul_add,smul_smul,edgeRatio_center,edgeRatio_weight]
    rfl
  rw [hh,hR]
  change P ((edgeRatio n) • d + Real.sqrt 2 • g + (edgeDen n)⁻¹ • x) +
      P ((-(edgeRatio n)) • d + Real.sqrt 2 • g + (edgeDen n)⁻¹ • x) = _
  rw [← map_add]
  have heq : ((edgeRatio n) • d + Real.sqrt 2 • g + (edgeDen n)⁻¹ • x) +
      ((-(edgeRatio n)) • d + Real.sqrt 2 • g + (edgeDen n)⁻¹ • x) =
      (2*Real.sqrt 2) • g + (2*(edgeDen n)⁻¹) • x := by
    module
  rw [heq,map_add,LinearMapClass.map_smul_of_tower,LinearMapClass.map_smul_of_tower,hp]

lemma edgeCriticalCut_norm_bound (n : ℕ) (F : EdgeSmoothCutoff) (φ : 𝓢(ℝ, ℂ)) :
    ‖edgeCriticalCut n F.funF φ‖ ≤ F.valueBound * ‖bulkSchwartzLp φ‖ := by
  let B := (edgePhysicalBasis n).repr
  let U := edgeBoundedSeqMul (fun j => F.funF (edgeShiftedEigen n j)) F.valueBound F.valueBound_pos
    (fun j => F.value_bound _)
  have h : B (edgeCriticalCut n F.funF φ) = U (B (bulkSchwartzLp φ)) := by
    ext j
    unfold U
    rw [edgeBoundedSeqMul_apply]
    exact edgeCriticalCut_coeff n _ _ F.value_nonnegative_zero j
  rw [← B.norm_map (edgeCriticalCut n F.funF φ),h,← B.norm_map (bulkSchwartzLp φ)]
  exact edgeBoundedSeqMul_bound _ _ _ _ _

private lemma edgeCritical_re_smul_inner (r : ℝ) (y z : BulkL2) :
    RCLike.re ⟪y,r • z⟫_ℂ = r*RCLike.re ⟪y,z⟫_ℂ := by
  change RCLike.re ⟪y,(r:ℂ) • z⟫_ℂ = _
  rw [inner_smul_right]
  change ((r:ℂ) * ⟪y,z⟫_ℂ).re = r * (⟪y,z⟫_ℂ).re
  simp [Complex.mul_re]

theorem edgeCritical_cutoff_ladder_defect_sq (n : ℕ) (F : EdgeSmoothCutoff) (φ : 𝓢(ℝ, ℂ)) :
    ‖edgeLower n (edgeCriticalCut n F.funF φ) - Real.sqrt 2 • edgeCriticalCut n F.funF φ‖^2 ≤
      2*Real.sqrt 2 * (edgeDen n)⁻¹ *
        ((F.valueBound * ‖bulkSchwartzLp φ‖) *
            (F.valueBound * ‖bulkSchwartzLp (bulkWeightX φ)‖ +
             2*(F.slopeBound * ‖bulkSchwartzLp (bulkD φ)‖) +
             8*F.lipBound * ‖bulkSchwartzLp φ‖)) := by
  let g := edgeCriticalCut n F.funF φ
  let x := bulkSchwartzLp (bulkWeightX (edgeCriticalCutSchwartz n F.funF φ))
  let P := edgeProjector n
  have hp : P g = g := edgeCriticalCut_in_band n F.funF φ F.value_nonnegative_zero
  have hi : ⟪g,P x⟫_ℂ = ⟪g,x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,edgeProjection_selfadjoint,hp]
  have hA : 2*RCLike.re ⟪g,edgeLower n g⟫_ℂ =
      2*Real.sqrt 2 * ‖g‖^2 + 2*(edgeDen n)⁻¹ * RCLike.re ⟪g,x⟫_ℂ := by
    have hh := congrArg (fun z : BulkL2 => RCLike.re ⟪g,z⟫_ℂ)
      (edgeCritical_sum_projected n F φ)
    change RCLike.re ⟪g,edgeLower n g+edgeRaise n g⟫_ℂ =
      RCLike.re ⟪g,(2*Real.sqrt 2) • g + (2*(edgeDen n)⁻¹) • P x⟫_ℂ at hh
    have hB : RCLike.re ⟪g,edgeRaise n g⟫_ℂ = RCLike.re ⟪g,edgeLower n g⟫_ℂ := by
      rw [← edgeLower_adjoint,ContinuousLinearMap.adjoint_inner_right]
      have hi := congrArg Complex.re (inner_conj_symm g (edgeLower n g))
      change (starRingEnd ℂ ⟪edgeLower n g,g⟫_ℂ).re = (⟪g,edgeLower n g⟫_ℂ).re at hi
      simpa only [Complex.conj_re] using hi
    simp only [inner_add_right,map_add,edgeCritical_re_smul_inner,hi,inner_self_eq_norm_sq,hB] at hh
    linarith
  have hgn := edgeCriticalCut_norm_bound n F φ
  have hxn := edgeCritical_cutoff_position_bound n F φ
  have hL : ‖edgeLower n g‖^2 ≤ (Real.sqrt 2)^2 * ‖g‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (edgeLower_bound n g) 2
  have hxg : -RCLike.re ⟪g,x⟫_ℂ ≤ ‖g‖ * ‖x‖ := by
    exact ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans (norm_inner_le_norm _ _)
  change ‖edgeLower n g - Real.sqrt 2 • g‖^2 ≤ _
  rw [norm_sub_sq (𝕜 := ℂ),edgeCritical_re_smul_inner,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (by norm_num)]
  rw [Real.sq_sqrt (by norm_num)] at hL
  have hnorm : RCLike.re ⟪edgeLower n g,g⟫_ℂ = RCLike.re ⟪g,edgeLower n g⟫_ℂ := by
    have hi := congrArg Complex.re (inner_conj_symm g (edgeLower n g))
    change (starRingEnd ℂ ⟪edgeLower n g,g⟫_ℂ).re = (⟪g,edgeLower n g⟫_ℂ).re at hi
    simpa only [Complex.conj_re] using hi
  rw [hnorm]
  change ‖g‖ ≤ _ at hgn
  change ‖x‖ ≤ _ at hxn
  have hc : 0 ≤ 2*Real.sqrt 2*(edgeDen n)⁻¹ :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (inv_nonneg.mpr (edgeDen_pos n).le)
  have hxg' := mul_le_mul_of_nonneg_left hxg hc
  have hprod := mul_le_mul hgn hxn (norm_nonneg _) (mul_nonneg F.valueBound_pos.le (norm_nonneg _))
  have hprod' := mul_le_mul_of_nonneg_left hprod hc
  have hh := congrArg ((Real.sqrt 2) * ·) hA
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hs := congrArg (fun t : ℝ => t * ‖g‖^2) hsq
  nlinarith

#print axioms edgeCritical_cutoff_ladder_defect_sq
end
end GinibreWall
