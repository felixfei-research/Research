import ASEPActualPalmPinnedAnchorSquaredCutoff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualDirectedPreserveWeight (v:Site) (B:Finset Site) (e:Site×Site):ℂ:=
  if e.1∈B then (if e.2=e.1+v then 1 else if e.2=e.1-v then -1 else 0) else 0

theorem actualDirectedPreserveWeightBound (v:Site) (B:Finset Site) (e:Site×Site):
    ‖actualDirectedPreserveWeight v B e‖≤1:=by
  unfold actualDirectedPreserveWeight
  split_ifs <;> simp

def actualDirectedPreserveKernel (v:Site) (n:ℕ) (f:Finset Site→ℂ) (B:Finset Site):ℂ:=
  if B.card=n then ∑e∈actualReferenceActiveEdges B,actualDirectedPreserveWeight v B e*(f (swapSet e.1 e.2 B)-f B) else 0

theorem actualDirectedPreserveKernelPoint (v:Site) (n:ℕ) (f:Finset Site→ℂ) (B:Finset Site):
    ENNReal.ofReal (‖actualDirectedPreserveKernel v n f B‖^2)≤
      (8*n:ℕ)*(if B.card=n then ∑e∈actualReferenceActiveEdges B,ENNReal.ofReal (‖f B-f (swapSet e.1 e.2 B)‖^2) else 0):=by
  by_cases h:B.card=n
  · simp only [actualDirectedPreserveKernel,h,if_true]
    have hs:=norm_sum_le (actualReferenceActiveEdges B) (fun e=>actualDirectedPreserveWeight v B e*(f (swapSet e.1 e.2 B)-f B))
    have hb: (∑e∈actualReferenceActiveEdges B,‖actualDirectedPreserveWeight v B e*(f (swapSet e.1 e.2 B)-f B)‖)≤
      ∑e∈actualReferenceActiveEdges B,‖f B-f (swapSet e.1 e.2 B)‖:=by
      apply Finset.sum_le_sum;intro e he
      rw [norm_mul,norm_sub_rev]
      simpa using mul_le_mul_of_nonneg_right (actualDirectedPreserveWeightBound v B e) (norm_nonneg _)
    have hc:=Finset.sum_mul_sq_le_sq_mul_sq (s:=actualReferenceActiveEdges B) (f:=fun _=> (1:ℝ)) (g:=fun e=>‖f B-f (swapSet e.1 e.2 B)‖)
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hc
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _),←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun _ _=>norm_nonneg _))).mpr (hs.trans hb)).trans
    apply hc.trans
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
    exact_mod_cast (actualReferenceActiveEdges_card B).trans_eq (by rw [h])
  · simp [actualDirectedPreserveKernel,h]

theorem actualDirectedPreserveKernelEnergy (v:Site) (n:ℕ) (f:Finset Site→ℂ):
    (∑' B,ENNReal.ofReal (‖actualDirectedPreserveKernel v n f B‖^2))≤(8*n:ℕ)*complexExchangeEnergy n f:=by
  apply (ENNReal.tsum_le_tsum (actualDirectedPreserveKernelPoint v n f)).trans_eq
  rw [ENNReal.tsum_mul_left,←actualReferenceFiniteEnergy]

theorem actualDirectedPreserveKernelL2 (v:Site) (n:ℕ) (f:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2):
    Summable fun B=>‖actualDirectedPreserveKernel v n f B‖^2:=by
  have hfM:homogeneousSqMass n f≠⊤:=by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hf]
    unfold homogeneousSqMass;apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
  have hE:complexExchangeEnergy n f≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hfM) (actualReferenceEnergy_le_mass n f)
  have hfin:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hE) (actualDirectedPreserveKernelEnergy v n f)
  simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hfin

theorem actualDirectedPreserveKernelHomogeneous (v:Site) (n:ℕ) (f:Finset Site→ℂ) (B:Finset Site) (hB:B.card≠n):
    actualDirectedPreserveKernel v n f B=0:=by simp [actualDirectedPreserveKernel,hB]

#print axioms actualDirectedPreserveKernelEnergy
#print axioms actualDirectedPreserveKernelL2
end
end ASEPTwoPin
