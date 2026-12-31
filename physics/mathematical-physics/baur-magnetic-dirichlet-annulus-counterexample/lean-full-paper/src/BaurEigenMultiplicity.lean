import BaurEigenPrefixMinmax
noncomputable section
open Real Set Filter
open scoped Topology InnerProductSpace ComplexConjugate BigOperators
namespace BaurAnnulus
set_option maxHeartbeats 1800000
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

theorem baur_gram_eigen_inner_relation {J:E→L[ℂ] F} {x y:E} {μ ν:ℝ}
    (hx:baurGram J x=(μ:ℂ)•x) (hy:baurGram J y=(ν:ℂ)•y):
    (μ:ℂ)*⟪x,y⟫_ℂ=(ν:ℂ)*⟪x,y⟫_ℂ := by
  have H:=baur_gram_selfadjoint J x y
  rw [hx,hy,inner_smul_left,inner_smul_right] at H
  simpa using H

theorem baur_prefix_covers_larger_gram {J:E→L[ℂ] F} {k:ℕ} (P:BaurEigenPrefix J (k+1))
    {w:E} {ν:ℝ} (hν:P.μ (Fin.last k)<ν) (hw:baurGram J w=(ν:ℂ)•w):
    w∈Submodule.span ℂ (range (fun i:Fin k=>P.v i.castSucc)) := by
  let u:=fun i:Fin k=>P.v i.castSucc
  let c:=fun i:Fin k=>⟪u i,w⟫_ℂ
  let z:=∑ i,c i•u i
  let y:=w-z
  have hu:Orthonormal ℂ u:=P.orthonormal.comp Fin.castSucc (Fin.castSucc_injective k)
  have hOrth:∀ i:Fin k,⟪u i,y⟫_ℂ=0:=by
    intro i
    unfold y z
    rw [inner_sub_right,hu.inner_right_sum c (Finset.mem_univ i)]
    exact sub_self _
  have hZ:baurGram J z=(ν:ℂ)•z:=by
    unfold z
    rw [map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul,show baurGram J (u i)=(P.μ i.castSucc:ℂ)•u i from P.eigen i.castSucc,smul_smul,smul_smul]
    congr 1
    rw [mul_comm (c i)]
    exact baur_gram_eigen_inner_relation (P.eigen i.castSucc) hw
  have hy:baurGram J y=(ν:ℂ)•y:=by
    unfold y
    rw [map_sub,hw,hZ,smul_sub]
  have hMax:=P.maximal (Fin.last k) y (fun i hi=>by
    have h:=Fin.castSucc_castPred i (Fin.lt_last_iff_ne_last.mp hi)
    rw [←h]
    exact hOrth (i.castPred (Fin.lt_last_iff_ne_last.mp hi)))
  rw [baur_gram_eigen_mass J hy] at hMax
  have hY:y=0:=by
    by_contra H
    have H':0<‖y‖^2:=sq_pos_of_pos (norm_pos_iff.mpr H)
    exact (not_lt_of_ge hMax) (mul_lt_mul_of_pos_right hν H')
  have he:w=z:=sub_eq_zero.mp hY
  rw [he]
  exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))

theorem baur_operator_eigen_to_gram {A:BaurActualFormData E F} {x:F} {t:ℝ}
    (hx:x≠0) (h:baurFriedrichsGraph A x ((t:ℂ)•x)):
    ∃ z:E,A.J z=x ∧ z≠0 ∧ 0<1+t ∧ baurGram A.J z=((1/(1+t):ℝ):ℂ)•z := by
  obtain ⟨z,hz,hq⟩:=(baur_form_data_operator A x ((t:ℂ)•x)).mp h
  have hz0:z≠0:=by intro H;exact hx (hz.symm.trans (H ▸ map_zero A.J))
  have hG:z=((1+t:ℝ):ℂ)•baurGram A.J z:=by
    apply ext_inner_left ℂ
    intro w
    rw [inner_smul_right,baur_gram_inner,A.inner_eq,hq,hz,inner_smul_right]
    push_cast
    ring
  have H:=A.inner_eq z z
  rw [hq,hz,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at H
  have H':‖z‖^2=(1+t)*‖x‖^2:=by
    apply (RCLike.ofReal_injective (K:=ℂ))
    rw [RCLike.ofReal_mul,RCLike.ofReal_add,RCLike.ofReal_one,RCLike.ofReal_pow,RCLike.ofReal_pow,add_mul,one_mul]
    exact H
  have ht:0<1+t:=by
    by_contra! ht
    have H:=mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg ‖x‖)
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hz0)]
  refine ⟨z,hz,hz0,ht,?_⟩
  have H:=congrArg (fun u:E=>(((1/(1+t):ℝ):ℂ)•u)) hG
  dsimp only at H
  rw [smul_smul] at H
  have hmul:(((1/(1+t):ℝ):ℂ)*((1+t:ℝ):ℂ))=1:=by norm_cast;field_simp
  rw [hmul,one_smul] at H
  exact H.symm

theorem baur_physical_prefix_covers_smaller {A:BaurActualFormData E F} {k:ℕ} (P:BaurEigenPrefix A.J (k+1))
    {x:F} {t:ℝ} (hx:x≠0) (ht:t<1/P.μ (Fin.last k)-1)
    (h:baurFriedrichsGraph A x ((t:ℂ)•x)):
    x∈Submodule.span ℂ (range (fun i:Fin k=>A.J (P.v i.castSucc))) := by
  obtain ⟨z,hz,hz0,hpos,hG⟩:=baur_operator_eigen_to_gram hx h
  have hμ:P.μ (Fin.last k)<1/(1+t):=by
    apply (lt_div_iff₀ hpos).mpr
    have HH:1+t<1/P.μ (Fin.last k):=by linarith
    have H:=mul_lt_mul_of_pos_left HH (P.pos (Fin.last k))
    have he:P.μ (Fin.last k)*(1/P.μ (Fin.last k))=1:=by field_simp [(P.pos _).ne']
    rw [he] at H
    exact H
  have hSpan:=baur_prefix_covers_larger_gram P hμ hG
  have H:x∈Submodule.map A.J.toLinearMap (Submodule.span ℂ (range (fun i:Fin k=>P.v i.castSucc))):=Submodule.mem_map.mpr ⟨z,hSpan,hz⟩
  rw [Submodule.map_span] at H
  have hEq:(⇑A.J.toLinearMap '' range (fun i:Fin k=>P.v i.castSucc))=range (fun i:Fin k=>A.J (P.v i.castSucc)):=by
    ext w
    constructor
    · rintro ⟨v,⟨i,rfl⟩,rfl⟩;exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩;exact ⟨_,⟨i,rfl⟩,rfl⟩
  rw [hEq] at H
  exact H

#print axioms baur_prefix_covers_larger_gram
#print axioms baur_operator_eigen_to_gram
#print axioms baur_physical_prefix_covers_smaller
end BaurAnnulus
