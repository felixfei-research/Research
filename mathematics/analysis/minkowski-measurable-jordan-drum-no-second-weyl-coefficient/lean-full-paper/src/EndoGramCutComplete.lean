import EndoActualSpectralCut
open Set Filter MeasureTheory EndoJordan
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem endo_cut_gram_complete {J : H→L[ℝ] F} {c : ℝ} {d : ℕ} (P : EndoSpectralCut J c d)
    (v : H) (μ : ℝ) (hμ : c≤μ) (hv : endoGram J v=μ • v) :
    v∈Submodule.span ℝ (range P.eigs.v) := by
  classical
  let a (i : Fin d):=⟪P.eigs.v i,v⟫_ℝ
  let w:=v-∑ i,a i • P.eigs.v i
  have hW : w∈endoResidual P.eigs.v := by
    apply (endo_residual_mem _ _).mpr
    intro i
    unfold w
    rw [inner_sub_right,inner_sum]
    simp_rw [real_inner_smul_right,orthonormal_iff_ite.mp P.eigs.orthonormal]
    rw [Finset.sum_eq_single i]
    · simp [a]
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  have hA (i : Fin d) : a i*P.eigs.μ i=a i*μ := by
    have H := endo_gram_selfadjoint J (P.eigs.v i) v
    rw [P.eigs.eigen,hv,real_inner_smul_left,real_inner_smul_right] at H
    unfold a
    linarith
  have hGram : endoGram J w=μ • w := by
    unfold w
    rw [map_sub,map_sum,smul_sub,Finset.smul_sum]
    rw [hv]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,P.eigs.eigen,smul_smul,smul_smul,hA,mul_comm]
  have hw : w=0 := by
    by_contra hn
    have H:=P.strict w hn hW
    have H' : ‖J w‖^2=μ*‖w‖^2 := by
      rw [←real_inner_self_eq_norm_sq,←endo_gram_inner,hGram,real_inner_smul_right,real_inner_self_eq_norm_sq]
    rw [H'] at H
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hμ (sq_nonneg _))) H
  have he : v=∑ i,a i • P.eigs.v i := sub_eq_zero.mp hw
  rw [he]
  exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))

theorem endo_gram_physical_eigen (J : H→L[ℝ] F) (v : H) {μ : ℝ} (hμ : 0<μ)
    (h : endoGram J v=μ • v) :
    endoGenericOperatorGraph J (J v) ((μ⁻¹-1) • J v) := by
  unfold endoGenericOperatorGraph endoGenericResolvent
  change J ((ContinuousLinearMap.adjoint J) (J v+(μ⁻¹-1) • J v))=J v
  have H : J v+(μ⁻¹-1) • J v=μ⁻¹ • J v := by
    calc
      _ = (1:ℝ) • J v+(μ⁻¹-1) • J v := by rw [one_smul]
      _ = μ⁻¹ • J v := by rw [←add_smul];congr 1;ring
  rw [H,map_smul]
  change J (μ⁻¹ • endoGram J v)=J v
  rw [h,smul_smul,inv_mul_cancel₀ hμ.ne',one_smul]

theorem endo_physical_gram_eigen (J : H→L[ℝ] F) (hJ : Function.Injective J) {x : F} {lam : ℝ}
    (hlam : 0≤lam) (h : endoGenericOperatorGraph J x (lam • x)) :
    ∃ v : H,J v=x ∧ endoGram J v=(1+lam)⁻¹ • v := by
  let v:=ContinuousLinearMap.adjoint J (x+lam • x)
  have hx : J v=x := h
  refine ⟨v,hx,?_⟩
  have H : v=(1+lam) • endoGram J v := by
    change ContinuousLinearMap.adjoint J (x+lam • x)=_
    rw [←hx,map_add,map_smul]
    change endoGram J v+lam • endoGram J v = _
    rw [add_smul,one_smul]
  have H' := congrArg (fun z=>(1+lam)⁻¹ • z) H
  dsimp only at H'
  rw [smul_smul,inv_mul_cancel₀ (by positivity : 1+lam≠0),one_smul] at H'
  exact H'.symm

#print axioms endo_cut_gram_complete
#print axioms endo_gram_physical_eigen
#print axioms endo_physical_gram_eigen
end EndoConnected
