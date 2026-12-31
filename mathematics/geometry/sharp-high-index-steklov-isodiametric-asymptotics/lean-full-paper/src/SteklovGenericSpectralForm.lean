import SteklovGenericOrderedSpectrum
noncomputable section
open Set Filter ContinuousLinearMap
open scoped InnerProductSpace Topology
namespace SharpSteklov
open EndoConnected
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
theorem steklov_generic_eigen_weak (J : E→L[ℝ] F)
    (v : steklovGenericHarmonic J) (μ : ℝ) (h : endoGram (steklovGenericTrace J) v=μ • v)
    (u : E) : ⟪J v.val,J u⟫_ℝ=μ*⟪v.val,u⟫_ℝ := by
  let w:=steklovGenericPart J u
  have hT:=steklov_generic_part_trace J u
  have H := (endo_gram_selfadjoint (steklovGenericTrace J) v w).trans (endo_gram_inner _ _ _)
  rw [h,real_inner_smul_left,hT] at H
  have H0 : ⟪v.val,(steklovGenericZero J).starProjection u⟫_ℝ=0 := by
    apply inner_eq_zero_symm.mp
    exact (Submodule.mem_orthogonal _ _).mp v.property _ ((steklovGenericZero J).orthogonalProjection u).property
  change μ*⟪v.val,u-(steklovGenericZero J).starProjection u⟫_ℝ=⟪J v.val,J u⟫_ℝ at H
  rw [inner_sub_right,H0,sub_zero] at H
  exact H.symm

theorem steklov_generic_prefix_complement (J : E→L[ℝ] F) {n : ℕ}
    (P : EndoEigenPrefix (steklovGenericTrace J) (n+1)) (u : E)
    (h : ∀ i : Fin n,⟪steklovGenericTrace J (P.v i.castSucc),J u⟫_ℝ=0) :
    ‖J u‖^2≤P.μ (Fin.last n)*‖u‖^2 := by
  let w:=steklovGenericPart J u
  have hT := steklov_generic_part_trace J u
  have hOrth (j : Fin (n+1)) (hj : j<Fin.last n) : ⟪P.v j,w⟫_ℝ=0 := by
    let i : Fin n:=⟨j.val,hj⟩
    have hi : i.castSucc=j:=Fin.ext rfl
    have H:=endo_gram_inner (steklovGenericTrace J) w (P.v j)
    rw [P.eigen,real_inner_smul_right,hT,←hi,real_inner_comm ((steklovGenericTrace J) (P.v i.castSucc)) (J u),h i] at H
    rw [←hi]
    exact inner_eq_zero_symm.mp ((mul_eq_zero.mp H).resolve_left (P.pos _).ne')
  have H := P.maximal (Fin.last n) w hOrth
  rw [hT] at H
  exact H.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (steklov_generic_part_norm J u) 2) (P.pos _).le)
#print axioms steklov_generic_eigen_weak
#print axioms steklov_generic_prefix_complement
end SharpSteklov
