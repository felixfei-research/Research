import BaurCompactNormMax
import BaurPhysicalFriedrichs
noncomputable section
open Real Set Filter
open scoped Topology InnerProductSpace
namespace BaurAnnulus
set_option maxHeartbeats 1800000
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

def baurGram (J:E→L[ℂ] F):E→L[ℂ] E := (ContinuousLinearMap.adjoint J).comp J

theorem baur_gram_inner (J:E→L[ℂ] F) (x y:E):
    ⟪x,baurGram J y⟫_ℂ=⟪J x,J y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right J x (J y)

theorem baur_gram_selfadjoint (J:E→L[ℂ] F) (x y:E):
    ⟪baurGram J x,y⟫_ℂ=⟪x,baurGram J y⟫_ℂ :=
  (ContinuousLinearMap.adjoint_inner_left J y (J x)).trans (baur_gram_inner J x y).symm

theorem baur_gram_max_vector (J:E→L[ℂ] F) {x:E} (hx:‖x‖=1) (hmax:‖J x‖=‖J‖):
    baurGram J x=((‖J‖^2:ℝ):ℂ)•x := by
  let L:=‖J‖^2
  have hL:0≤L:=sq_nonneg _
  have H:‖baurGram J x‖≤L := by
    change ‖ContinuousLinearMap.adjoint J (J x)‖≤_
    have h:‖ContinuousLinearMap.adjoint J‖=‖J‖:=ContinuousLinearMap.adjoint.norm_map J
    have HH:=(ContinuousLinearMap.adjoint J).le_opNorm (J x)
    rw [h,hmax] at HH
    simpa [L,pow_two] using HH
  have hInn: RCLike.re ⟪baurGram J x,((L:ℝ):ℂ)•x⟫_ℂ=L^2 := by
    rw [inner_smul_right,baur_gram_selfadjoint,baur_gram_inner,inner_self_eq_norm_sq_to_K,hmax]
    simp only [←RCLike.ofReal_pow,RCLike.mul_re,RCLike.ofReal_re,RCLike.ofReal_im,mul_zero,sub_zero]
    rw [RCLike.re_to_complex,Complex.ofReal_re]
    change L*L=L^2
    ring
  have hN:‖((L:ℝ):ℂ)•x‖=L := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hL,hx,mul_one]
  have hSq:=norm_sub_sq (𝕜:=ℂ) (baurGram J x) (((L:ℝ):ℂ)•x)
  rw [hInn,hN] at hSq
  have H2:=pow_le_pow_left₀ (norm_nonneg _) H 2
  have h0:‖baurGram J x-((L:ℝ):ℂ)•x‖=0:=by nlinarith [norm_nonneg (baurGram J x-((L:ℝ):ℂ)•x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

theorem baur_compact_top_eigen (J:E→L[ℂ] F) (hJ:0<‖J‖) (hc:BaurSequentialCompactLinear J):
    ∃ x:E,‖x‖=1 ∧ baurGram J x=((‖J‖^2:ℝ):ℂ)•x := by
  obtain ⟨x,hx,hmax⟩:=baur_compact_norm_attained J hJ hc
  exact ⟨x,hx,baur_gram_max_vector J hx hmax⟩

theorem baur_gram_eigen_mass (J:E→L[ℂ] F) {x:E} {μ:ℝ} (h:baurGram J x=(μ:ℂ)•x):
    ‖J x‖^2=μ*‖x‖^2 := by
  have H:=congrArg RCLike.re (baur_gram_inner J x x)
  rw [h,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at H
  simp only [←RCLike.ofReal_pow,RCLike.mul_re,RCLike.ofReal_re,RCLike.ofReal_im,mul_zero,sub_zero] at H
  exact H.symm

theorem baur_gram_eigen_physical (A:BaurActualFormData E F) {x:E} {μ:ℝ}
    (hμ:0<μ) (h:baurGram A.J x=(μ:ℂ)•x):
    baurFriedrichsGraph A (A.J x) (((1/μ-1:ℝ):ℂ)•A.J x) := by
  unfold baurFriedrichsGraph baurGenericOperatorGraph baurGenericResolvent
  simp only [ContinuousLinearMap.comp_apply,map_add,map_smul]
  change A.J (baurGram A.J x)+((1/μ-1:ℝ):ℂ)•A.J (baurGram A.J x)=A.J x
  rw [h,map_smul,smul_smul,←add_smul]
  have he:((μ:ℂ)+((1/μ-1:ℝ):ℂ)*(μ:ℂ))=1:=by
    norm_cast
    field_simp
    ring
  rw [he,one_smul]

#print axioms baur_gram_max_vector
#print axioms baur_compact_top_eigen
#print axioms baur_gram_eigen_mass
#print axioms baur_gram_eigen_physical
end BaurAnnulus
