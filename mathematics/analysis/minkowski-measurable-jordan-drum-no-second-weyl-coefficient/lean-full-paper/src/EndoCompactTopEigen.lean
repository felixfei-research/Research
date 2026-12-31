import EndoCompactNormMax
noncomputable section
open Real Set Filter
open scoped Topology InnerProductSpace
namespace EndoConnected
set_option maxHeartbeats 1800000
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

def endoGram (J:E→L[ℝ] F):E→L[ℝ] E := (ContinuousLinearMap.adjoint J).comp J

theorem endo_gram_inner (J:E→L[ℝ] F) (x y:E):
    ⟪x,endoGram J y⟫_ℝ=⟪J x,J y⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_right J x (J y)

theorem endo_gram_selfadjoint (J:E→L[ℝ] F) (x y:E):
    ⟪endoGram J x,y⟫_ℝ=⟪x,endoGram J y⟫_ℝ :=
  (ContinuousLinearMap.adjoint_inner_left J y (J x)).trans (endo_gram_inner J x y).symm

theorem endo_gram_max_vector (J:E→L[ℝ] F) {x:E} (hx:‖x‖=1) (hmax:‖J x‖=‖J‖):
    endoGram J x=((‖J‖^2:ℝ):ℝ)•x := by
  let L:=‖J‖^2
  have hL:0≤L:=sq_nonneg _
  have H:‖endoGram J x‖≤L := by
    change ‖ContinuousLinearMap.adjoint J (J x)‖≤_
    have h:‖ContinuousLinearMap.adjoint J‖=‖J‖:=ContinuousLinearMap.adjoint.norm_map J
    have HH:=(ContinuousLinearMap.adjoint J).le_opNorm (J x)
    rw [h,hmax] at HH
    simpa [L,pow_two] using HH
  have hInn: ⟪endoGram J x,L•x⟫_ℝ=L^2 := by
    rw [real_inner_smul_right,endo_gram_selfadjoint,endo_gram_inner,real_inner_self_eq_norm_sq,hmax]
    change L*L=L^2
    ring
  have hN:‖((L:ℝ):ℝ)•x‖=L := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hL,hx,mul_one]
  have hSq:=norm_sub_sq_real (endoGram J x) (((L:ℝ):ℝ)•x)
  rw [hInn,hN] at hSq
  have H2:=pow_le_pow_left₀ (norm_nonneg _) H 2
  have h0:‖endoGram J x-((L:ℝ):ℝ)•x‖=0:=by nlinarith [norm_nonneg (endoGram J x-((L:ℝ):ℝ)•x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

theorem endo_compact_top_eigen (J:E→L[ℝ] F) (hJ:0<‖J‖) (hc:EndoSequentialCompactLinear J):
    ∃ x:E,‖x‖=1 ∧ endoGram J x=((‖J‖^2:ℝ):ℝ)•x := by
  obtain ⟨x,hx,hmax⟩:=endo_compact_norm_attained J hJ hc
  exact ⟨x,hx,endo_gram_max_vector J hx hmax⟩

theorem endo_gram_eigen_mass (J:E→L[ℝ] F) {x:E} {μ:ℝ} (h:endoGram J x=(μ:ℝ)•x):
    ‖J x‖^2=μ*‖x‖^2 := by
  have H:=endo_gram_inner J x x
  rw [h,real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at H
  exact H.symm

#print axioms endo_gram_max_vector
#print axioms endo_compact_top_eigen
#print axioms endo_gram_eigen_mass
end EndoConnected
