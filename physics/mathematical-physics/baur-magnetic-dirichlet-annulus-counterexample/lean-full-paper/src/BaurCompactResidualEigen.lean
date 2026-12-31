import BaurCompactTopEigen
noncomputable section
open Real Set Filter
open scoped Topology InnerProductSpace
namespace BaurAnnulus
set_option maxHeartbeats 1800000
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

def baurResidual {k:ℕ} (v:Fin k→E):Submodule ℂ E:=(Submodule.span ℂ (range v))ᗮ

theorem baur_residual_mem {k:ℕ} (v:Fin k→E) (x:E):
    x∈baurResidual v ↔ ∀ i,⟪v i,x⟫_ℂ=0 := by
  change x∈(Submodule.span ℂ (range v))ᗮ ↔ _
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

instance {k:ℕ} (v:Fin k→E):CompleteSpace (baurResidual v):=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

theorem baur_residual_nonzero_of_infinite {k:ℕ} (v:Fin k→E) (hInf:¬FiniteDimensional ℂ E):
    baurResidual v≠⊥ := by
  intro h
  let M:=Submodule.span ℂ (range v)
  letI:FiniteDimensional ℂ M:=FiniteDimensional.span_of_finite ℂ (finite_range v)
  letI:CompleteSpace M:=FiniteDimensional.complete ℂ M
  have htop:M=⊤:=Submodule.orthogonal_eq_bot_iff.mp h
  exact hInf (FiniteDimensional.of_injective (LinearEquiv.ofTop M htop).symm.toLinearMap (LinearEquiv.ofTop M htop).symm.injective)

def baurResidualInclusion (J:E→L[ℂ] F) {k:ℕ} (v:Fin k→E):(baurResidual v)→L[ℂ] F :=
  J.comp (baurResidual v).subtypeL

theorem baur_residual_compact (J:E→L[ℂ] F) (hc:BaurSequentialCompactLinear J) {k:ℕ} (v:Fin k→E):
    BaurSequentialCompactLinear (baurResidualInclusion J v) := by
  intro x hx
  obtain ⟨y,φ,hφ,hlim⟩:=hc (fun n=>(x n:E)) hx
  exact ⟨y,φ,hφ,hlim⟩

theorem baur_gram_residual_invariant (J:E→L[ℂ] F) {k:ℕ} (v:Fin k→E) (μ:Fin k→ℝ)
    (hμ:∀ i,baurGram J (v i)=(μ i:ℂ)•v i) {x:E} (hx:x∈baurResidual v):
    baurGram J x∈baurResidual v := by
  rw [baur_residual_mem] at hx ⊢
  intro i
  rw [←baur_gram_selfadjoint,hμ,inner_smul_left,hx,mul_zero]

theorem baur_residual_top_eigen (J:E→L[ℂ] F) (hJ:Function.Injective J) (hc:BaurSequentialCompactLinear J)
    {k:ℕ} (v:Fin k→E) (μ:Fin k→ℝ) (hμ:∀ i,baurGram J (v i)=(μ i:ℂ)•v i)
    (hS:baurResidual v≠⊥):
    ∃ x:E,∃ q:ℝ,0<q ∧ ‖x‖=1 ∧ x∈baurResidual v ∧ baurGram J x=(q:ℂ)•x ∧
      ∀ w∈baurResidual v,‖J w‖^2≤q*‖w‖^2 := by
  let S:=baurResidual v
  let T:=baurResidualInclusion J v
  have hT:Function.Injective T:=hJ.comp Subtype.val_injective
  have hT0:T≠0:=by
    intro h
    apply hS
    rw [Submodule.eq_bot_iff]
    intro x hx
    have H:T ⟨x,hx⟩=T 0:=by rw [h];rfl
    exact congrArg Subtype.val (hT H)
  have hTp:0<‖T‖:=lt_of_le_of_ne (ContinuousLinearMap.opNorm_nonneg T) (Ne.symm (fun h=>hT0 ((ContinuousLinearMap.opNorm_zero_iff T).mp h)))
  obtain ⟨x,hx,hGram⟩:=baur_compact_top_eigen T hTp (baur_residual_compact J hc v)
  let q:=‖T‖^2
  have hq:0<q:=sq_pos_of_pos hTp
  have hxS:(x:E)∈S:=x.property
  have hX:baurGram J (x:E)∈S:=baur_gram_residual_invariant J v μ hμ hxS
  have hI:(⟨baurGram J (x:E),hX⟩:S)=(q:ℂ)•x := by
    apply ext_inner_left ℂ
    intro w
    change ⟪(w:E),baurGram J (x:E)⟫_ℂ=⟪(w:E),(q:ℂ)•(x:E)⟫_ℂ
    rw [baur_gram_inner]
    have H:=baur_gram_inner T w x
    rw [hGram] at H
    exact H.symm
  refine ⟨x,q,hq,hx,hxS,congrArg Subtype.val hI,?_⟩
  intro w hw
  have H:=pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (⟨w,hw⟩:S)) 2
  change ‖J w‖^2≤(‖T‖*‖w‖)^2 at H
  rw [mul_pow] at H
  exact H

#print axioms baur_residual_nonzero_of_infinite
#print axioms baur_residual_compact
#print axioms baur_residual_top_eigen
end BaurAnnulus
