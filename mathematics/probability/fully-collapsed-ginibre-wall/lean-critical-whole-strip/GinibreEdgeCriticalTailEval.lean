import GinibreEdgeCriticalTailMode
import GinibreEdgeCriticalKernel

open NormedSpace MeasureTheory Filter Set
open scoped Topology Real SchwartzMap ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2100000

def edgeTailEvalCoeff (n j : ℕ) (v : ℝ) : ℝ :=
  edgeRatio n * deriv (edgeModeReal n j) v + (edgeDen n)⁻¹*v*edgeModeReal n j v

lemma edgeTail_mode_lower (n j : ℕ) (v : ℝ) :
    edgeTailEvalCoeff n j v + Real.sqrt 2*edgeModeReal n j v =
      match j with
      | 0 => 0
      | k+1 => bulkWeightDown (bulkN n) k * edgeModeReal n k v := by
  let N := edgeModelN n
  let f (k : ℕ) := edgeModeReal n k
  let g (k : ℕ) := bulkPhysicalSchwartz N (edgeModelN_pos n) (edgeCenter n) k
  have hg (k : ℕ) : ⇑(g k) = fun t => (f k t:ℂ) := funext (bulkSchwartzCastReal_apply (f k))
  have hd (k : ℕ) : deriv (g k) = fun t => ((deriv (⇑(f k)) t : ℝ):ℂ) := by
    funext t
    rw [hg]
    exact (((f k).differentiable t).hasDerivAt.ofReal_comp).deriv
  have hC : edgeRatio n * bulkChart N (edgeCenter n) v =
      Real.sqrt 2+(edgeDen n)⁻¹*v := by
    unfold bulkChart
    rw [mul_add,edgeRatio_center]
    rw [show edgeRatio n * (v / N) = (edgeRatio n*N⁻¹)*v by ring,edgeRatio_weight]
  have hel (j : ℕ) (x : ℝ) :
      edgeRatio n * (deriv (f j) v + bulkChart N (edgeCenter n) v * f j v) =
        edgeTailEvalCoeff n j v + Real.sqrt 2*f j v := by
    unfold edgeTailEvalCoeff f
    unfold f at *
    rw [mul_add,←mul_assoc,hC]
    ring
  cases j with
  | zero =>
    have h := congrArg (fun u : 𝓢(ℝ,ℂ) => u v)
      (bulkPhysicalSchwartz_lower_zero N (edgeModelN_pos n) (edgeCenter n))
    change bulkLowerCore N (edgeCenter n) (g 0) v = (0:ℂ) at h
    rw [bulkLowerCore_apply,hd] at h
    simp only [hg,Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_add] at h
    have hz : deriv (f 0) v+bulkChart N (edgeCenter n) v*f 0 v = 0 := by exact_mod_cast h
    rw [← hel 0 0,hz,mul_zero]
  | succ k =>
    have h := congrArg (fun u : 𝓢(ℝ,ℂ) => u v)
      (bulkPhysicalSchwartz_lower_succ N (edgeModelN_pos n) (edgeCenter n) k)
    change bulkLowerCore N (edgeCenter n) (g (k+1)) v = (bulkWeightDown N k : ℝ) • g k v at h
    rw [bulkLowerCore_apply,hd] at h
    simp only [hg,Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_add] at h
    have hR := Complex.ofReal_injective h
    rw [← hel (k+1) 0,hR,← mul_assoc]
    exact congrArg (· * f k v) (edgeWeightDown_scaled n k)

lemma edgeTail_real_eval_norm_sq (n : ℕ) (c : ℕ → ℝ) :
    ‖∑ j ∈ Finset.range (n+1), (c j:ℂ) • edgePhysicalBasis n j‖^2 =
      ∑ j ∈ Finset.range (n+1), (c j)^2 := by
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ),inner_sum,sum_inner,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal]
  have hh := (edgePhysicalBasis n).orthonormal.inner_left_right_finset
    (s := Finset.range (n+1)) (a := fun i j => ((c i:ℂ)*(c j:ℂ)))
  simp only [smul_eq_mul] at hh
  simp_rw [Finset.mul_sum,←mul_assoc]
  rw [hh]
  change (∑ k ∈ Finset.range (n+1), (c k:ℂ)*(c k:ℂ)).re = _
  simp only [Complex.re_sum,← Complex.ofReal_mul,Complex.ofReal_re,pow_two]

theorem edgeCritical_eval_defect_sq (n : ℕ) (v : ℝ) :
    ‖edgeRaise n (edgeRawEval n v) - Real.sqrt 2 • edgeRawEval n v‖^2 =
       ∑ j ∈ Finset.range (n+1), (edgeTailEvalCoeff n j v)^2 := by
  let B := edgePhysicalBasis n
  rw [← edgeTail_real_eval_norm_sq n (fun j => edgeTailEvalCoeff n j v)]
  congr 2
  apply B.repr.injective
  ext j
  have hEval (i : ℕ) : (B.repr (edgeRawEval n v)) i =
      if i < n+1 then (edgeModeReal n i v:ℂ) else 0 := by
    rw [HilbertBasis.repr_apply_apply,edgeRawEval_basis,←edgeModeReal_coe]
    simp [Complex.conj_ofReal]
  have hSum : B.repr (∑ i ∈ Finset.range (n+1), (edgeTailEvalCoeff n i v:ℂ) • B i) j =
      if j < n+1 then (edgeTailEvalCoeff n j v:ℂ) else 0 := by
    rw [HilbertBasis.repr_apply_apply]
    simp only [inner_sum,inner_smul_right,B,edgeBasis_inner]
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr h)]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
    · apply Finset.sum_eq_zero
      intro i hi
      have hn : j ≠ i := fun e => h (e ▸ Finset.mem_range.mp hi)
      simp [hn]
  rw [map_sub,lp.coeFn_sub,Pi.sub_apply]
  have hsv : B.repr (Real.sqrt 2 • edgeRawEval n v) j =
      ((Real.sqrt 2):ℂ) * B.repr (edgeRawEval n v) j := by
    change B.repr ((Real.sqrt 2:ℂ) • edgeRawEval n v) j = _
    rw [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rw [hsv,hEval j,hSum]
  have hOld (z : BulkL2) : B.repr z =
      (bulkPhysicalBasis (edgeModelN n) (edgeModelN_pos n) (edgeCenter n)).repr z := by
    unfold B
    rw [edgePhysicalBasis_eq_old]
  have hr (j : ℕ) : B.repr (edgeRaise n (edgeRawEval n v)) j =
      (edgeRatio n:ℂ)*B.repr
        (bulkFiniteRaise (edgeModelN n) (edgeModelN_pos n) (edgeCenter n)
          (edgeEnergy n) (edgeEnergy_pos n) (edgeRawEval n v)) j := by
    unfold edgeRaise
    rw [ContinuousLinearMap.smul_apply]
    change B.repr ((edgeRatio n:ℂ) • _) j = _
    rw [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rw [hr]
  cases j with
  | zero =>
    rw [hOld,bulkFiniteRaise_coeff_zero,mul_zero,if_pos (by omega),if_pos (by omega)]
    have h := edgeTail_mode_lower n 0 v
    rw [zero_sub]
    push_cast
    exact_mod_cast (show -(Real.sqrt 2*edgeModeReal n 0 v) = edgeTailEvalCoeff n 0 v by linarith)
  | succ k =>
    rw [hOld,bulkFiniteRaise_coeff_succ]
    by_cases h : k+1 < n+1
    · rw [if_pos ((edgeThreshold_iff n _).2 h),if_pos h,if_pos h,←hOld,hEval k,
        if_pos (by omega),←mul_assoc,←Complex.ofReal_mul,edgeWeightDown_scaled]
      have hlo := edgeTail_mode_lower n (k+1) v
      change _ + _ = bulkWeightDown (bulkN n) k * edgeModeReal n k v at hlo
      simpa only [Complex.ofReal_sub,Complex.ofReal_mul] using congrArg Complex.ofReal
        (show bulkWeightDown (bulkN n) k*edgeModeReal n k v -
        Real.sqrt 2*edgeModeReal n (k+1) v = edgeTailEvalCoeff n (k+1) v by linarith)
    · simp [(edgeThreshold_iff n _).not.mpr h,h]

#print axioms edgeCritical_eval_defect_sq
end
end GinibreWall
