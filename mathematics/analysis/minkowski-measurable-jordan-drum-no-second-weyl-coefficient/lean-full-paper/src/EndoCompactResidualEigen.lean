import EndoCompactTopEigen
noncomputable section
open Real Set Filter
open scoped Topology InnerProductSpace
namespace EndoConnected
set_option maxHeartbeats 1800000
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

def endoResidual {k:ℕ} (v:Fin k→E):Submodule ℝ E:=(Submodule.span ℝ (range v))ᗮ

theorem endo_residual_mem {k:ℕ} (v:Fin k→E) (x:E):
    x∈endoResidual v ↔ ∀ i,⟪v i,x⟫_ℝ=0 := by
  change x∈(Submodule.span ℝ (range v))ᗮ ↔ _
  rw [Submodule.mem_orthogonal]
  constructor
  · intro H i
    exact H _ (Submodule.subset_span (mem_range_self i))
  · intro H y hy
    induction hy using Submodule.span_induction with
    | mem y hy=>obtain ⟨i,rfl⟩:=hy;exact H i
    | zero=>simp
    | add y z hy hz hY hZ=>rw [inner_add_left,hY,hZ,add_zero]
    | smul a y hy hY=>rw [inner_smul_left,hY,mul_zero]

instance {k:ℕ} (v:Fin k→E):CompleteSpace (endoResidual v):=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

theorem endo_residual_nonzero_of_infinite {k:ℕ} (v:Fin k→E) (hInf:¬FiniteDimensional ℝ E):
    endoResidual v≠⊥ := by
  intro h
  let M:=Submodule.span ℝ (range v)
  letI:FiniteDimensional ℝ M:=FiniteDimensional.span_of_finite ℝ (finite_range v)
  letI:CompleteSpace M:=FiniteDimensional.complete ℝ M
  have htop:M=⊤:=Submodule.orthogonal_eq_bot_iff.mp h
  exact hInf (FiniteDimensional.of_injective (LinearEquiv.ofTop M htop).symm.toLinearMap (LinearEquiv.ofTop M htop).symm.injective)

def endoResidualInclusion (J:E→L[ℝ] F) {k:ℕ} (v:Fin k→E):(endoResidual v)→L[ℝ] F :=
  J.comp (endoResidual v).subtypeL

theorem endo_residual_compact (J:E→L[ℝ] F) (hc:EndoSequentialCompactLinear J) {k:ℕ} (v:Fin k→E):
    EndoSequentialCompactLinear (endoResidualInclusion J v) := by
  intro x hx
  obtain ⟨y,φ,hφ,hlim⟩:=hc (fun n=>(x n:E)) hx
  exact ⟨y,φ,hφ,hlim⟩

theorem endo_gram_residual_invariant (J:E→L[ℝ] F) {k:ℕ} (v:Fin k→E) (μ:Fin k→ℝ)
    (hμ:∀ i,endoGram J (v i)=(μ i:ℝ)•v i) {x:E} (hx:x∈endoResidual v):
    endoGram J x∈endoResidual v := by
  rw [endo_residual_mem] at hx ⊢
  intro i
  rw [←endo_gram_selfadjoint,hμ,inner_smul_left,hx,mul_zero]

theorem endo_residual_top_eigen (J:E→L[ℝ] F) (hJ:Function.Injective J) (hc:EndoSequentialCompactLinear J)
    {k:ℕ} (v:Fin k→E) (μ:Fin k→ℝ) (hμ:∀ i,endoGram J (v i)=(μ i:ℝ)•v i)
    (hS:endoResidual v≠⊥):
    ∃ x:E,∃ q:ℝ,0<q ∧ ‖x‖=1 ∧ x∈endoResidual v ∧ endoGram J x=(q:ℝ)•x ∧
      ∀ w∈endoResidual v,‖J w‖^2≤q*‖w‖^2 := by
  let S:=endoResidual v
  let T:=endoResidualInclusion J v
  have hT:Function.Injective T:=hJ.comp Subtype.val_injective
  have hT0:T≠0:=by
    intro h
    apply hS
    rw [Submodule.eq_bot_iff]
    intro x hx
    have H:T ⟨x,hx⟩=T 0:=by rw [h];rfl
    exact congrArg Subtype.val (hT H)
  have hTp:0<‖T‖:=lt_of_le_of_ne (ContinuousLinearMap.opNorm_nonneg T) (Ne.symm (fun h=>hT0 ((ContinuousLinearMap.opNorm_zero_iff T).mp h)))
  obtain ⟨x,hx,hGram⟩:=endo_compact_top_eigen T hTp (endo_residual_compact J hc v)
  let q:=‖T‖^2
  have hq:0<q:=sq_pos_of_pos hTp
  have hxS:(x:E)∈S:=x.property
  have hX:endoGram J (x:E)∈S:=endo_gram_residual_invariant J v μ hμ hxS
  have hI:(⟨endoGram J (x:E),hX⟩:S)=(q:ℝ)•x := by
    apply ext_inner_left ℝ
    intro w
    change ⟪(w:E),endoGram J (x:E)⟫_ℝ=⟪(w:E),(q:ℝ)•(x:E)⟫_ℝ
    rw [endo_gram_inner]
    have H:=endo_gram_inner T w x
    rw [hGram] at H
    exact H.symm
  refine ⟨x,q,hq,hx,hxS,congrArg Subtype.val hI,?_⟩
  intro w hw
  have H:=pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (⟨w,hw⟩:S)) 2
  change ‖J w‖^2≤(‖T‖*‖w‖)^2 at H
  rw [mul_pow] at H
  exact H

#print axioms endo_residual_nonzero_of_infinite
#print axioms endo_residual_compact
#print axioms endo_residual_top_eigen
end EndoConnected
