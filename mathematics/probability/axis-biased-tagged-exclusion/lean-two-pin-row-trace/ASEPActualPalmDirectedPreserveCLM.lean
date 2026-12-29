import ASEPActualPalmBallisticPinnedMeanGlobal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualDirectedPreserveLinear (v:Site) (n:ℕ):GlobalCloudL2→ₗ[ℂ] GlobalCloudL2 where
  toFun:=actualDirectedPreserveLp v n
  map_add' f g:=by
    apply Subtype.ext;funext B
    change actualDirectedPreserveKernel v n (⇑(f+g)) B= (⇑(actualDirectedPreserveLp v n f+actualDirectedPreserveLp v n g)) B
    simp only [lp.coeFn_add,Pi.add_apply]
    change actualDirectedPreserveKernel v n (fun C=>f C+g C) B=actualDirectedPreserveKernel v n f B+actualDirectedPreserveKernel v n g B
    unfold actualDirectedPreserveKernel
    split_ifs
    · rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro e he;ring
    · simp
  map_smul' c f:=by
    apply Subtype.ext;funext B
    change actualDirectedPreserveKernel v n (⇑(c • f)) B=(⇑(c • actualDirectedPreserveLp v n f)) B
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    change actualDirectedPreserveKernel v n (fun C=>c*f C) B=c*actualDirectedPreserveKernel v n f B
    unfold actualDirectedPreserveKernel
    split_ifs
    · rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro e he;ring
    · simp

theorem actualDirectedPreserveLp_norm (v:Site) (n:ℕ) (f:GlobalCloudL2):
    ‖actualDirectedPreserveLp v n f‖≤16*(n:ℝ)*‖f‖:=by
  let g:=actualDirectedPreserveLp v n f
  have h:ENNReal.ofReal (‖g‖^2)≤(8*n:ℕ)*(32*n:ℕ)*ENNReal.ofReal (‖f‖^2):=by
    rw [actualGlobalCloudL2_mass]
    change (∑'B,ENNReal.ofReal (‖actualDirectedPreserveKernel v n f B‖^2))≤_
    exact (actualDirectedPreserveKernelEnergy v n f).trans_eq rfl |>.trans (by
      rw [mul_assoc];exact mul_le_mul_left' (actualPalmReferenceEnergyLeNorm n f) _)
  push_cast at h
  rw [←ENNReal.ofReal_ofNat (n:=8),←ENNReal.ofReal_ofNat (n:=32),←ENNReal.ofReal_natCast (n:=n)] at h
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)] at h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  convert h using 1 <;> ring

def actualDirectedPreserveCLM (v:Site) (n:ℕ):GlobalCloudL2→L[ℂ] GlobalCloudL2:=
  (actualDirectedPreserveLinear v n).mkContinuous (16*(n:ℝ)) (actualDirectedPreserveLp_norm v n)

#print axioms actualDirectedPreserveLp_norm
#print axioms actualDirectedPreserveCLM
end
end ASEPTwoPin
