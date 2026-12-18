import MZBernsteinComplexFlowDraft
import MZBernsteinVariationDraft

open Set MeasureTheory
open scoped Interval Matrix Matrix.Norms.Elementwise Topology
namespace MZResidue.Bernstein
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 160000

open FiniteAuxiliary
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "Mat" => Matrix I I ℂ
local notation "E" => EuclideanSpace ℂ I
local notation "Op" => (E →L[ℂ] E)
local notation "asOp" => TimeJet.timeJetToOp
noncomputable def asMatrix (A : Op) : Mat := (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)).symm A

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]

noncomputable def physicalReal (F : (E × W) →L[ℝ] (E × W)) : E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E W).comp (F.comp
    ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] W)))

theorem physicalReal_apply (F : (E × W) →L[ℝ] (E × W)) (v : E) :
    physicalReal F v=(F (v,0)).1 := rfl

theorem physicalReal_complex (F : (E × W) →L[ℝ] (E × W))
    (hF : ∀ a : ℂ,∀ v,F (a • v)=a • F v) :
    ∀ a : ℂ,∀ v,physicalReal F (a • v)=a • physicalReal F v := by
  intro a v
  have hh := congrArg Prod.fst (hF a (v,(0:W)))
  simpa only [Prod.smul_mk,smul_zero,physicalReal_apply] using hh

noncomputable def physicalMatrix (F : (E × W) →L[ℝ] (E × W))
    (hF : ∀ a : ℂ,∀ v,F (a • v)=a • F v) : Mat :=
  asMatrix (liftComplex (physicalReal F) (physicalReal_complex F hF))

theorem asMatrix_entry (B : Op) (i j : I) :
    asMatrix B i j=(B (EuclideanSpace.basisFun I ℂ j)) i := by
  change LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun I ℂ) (B : E →ₗ[ℂ] E) i j = _
  rw [LinearMap.toMatrixOrthonormal_apply_apply,←OrthonormalBasis.repr_apply_apply]
  rfl

theorem asMatrix_toOp (B : Op) : asOp (asMatrix B)=B := by
  rw [TimeJet.timeJetToOp_apply,asMatrix,StarAlgEquiv.apply_symm_apply]

theorem physicalMatrix_toOp (F : (E × W) →L[ℝ] (E × W)) (hF) (v : E) :
    asOp (physicalMatrix F hF) v=(F (v,0)).1 := by
  rw [TimeJet.timeJetToOp_apply,physicalMatrix,asMatrix,StarAlgEquiv.apply_symm_apply]
  rfl

theorem physicalMatrix_entry (F : (E × W) →L[ℝ] (E × W)) (hF) (i j : I) :
    physicalMatrix F hF i j=((F (EuclideanSpace.basisFun I ℂ j,0)).1) i := by
  rw [physicalMatrix,asMatrix_entry]
  rfl

noncomputable def flowMatrix (A : (E × W) →L[ℝ] (E × W))
    (hA : ∀ a : ℂ,∀ v,A (a • v)=a • A v) (t : ℝ) : Mat :=
  physicalMatrix (flow A t) (flow_preserves_complex A hA t)

noncomputable def flowMatrixDeriv (A : (E × W) →L[ℝ] (E × W))
    (hA : ∀ a : ℂ,∀ v,A (a • v)=a • A v) (t : ℝ) : Mat :=
  physicalMatrix (A*flow A t) (by
    intro a v
    rw [ContinuousLinearMap.mul_apply,flow_preserves_complex A hA,hA,ContinuousLinearMap.mul_apply])

theorem flowMatrix_zero (A : (E × W) →L[ℝ] (E × W)) (hA) : flowMatrix A hA 0=1 := by
  ext i j
  rw [flowMatrix,physicalMatrix_entry,flow_zero,ContinuousLinearMap.one_apply,Matrix.one_apply]
  have he := orthonormal_iff_ite.mp (EuclideanSpace.basisFun I ℂ).orthonormal i j
  simpa only [←OrthonormalBasis.repr_apply_apply,EuclideanSpace.basisFun_repr] using he

theorem matrix_flow_jets (A : (E × W) →L[ℝ] (E × W)) (hA) :
    let Z : ℕ → ℝ → Mat := fun k => if k=0 then flowMatrix A hA else flowMatrixDeriv A hA
    let M : ℕ → ℝ := fun k => if k=0 then 1 else ‖A‖
    (∀ k,0≤M k) ∧
    (∀ k≤1,∀ i j,ContinuousOn (fun t => Z k t i j) (Ici 0)) ∧
    (∀ i j t, HasDerivAt (fun s => Z 0 s i j) (Z 1 t i j) t) ∧
    (∀ k≤1,∀ i j t,0<t → ‖Z k t i j‖≤M k*Real.exp (‖A‖*t)) := by
  intro Z M
  let b := EuclideanSpace.basisFun I ℂ
  let y (j : I) : E × W := (b j,0)
  let proj (i : I) : E →L[ℝ] ℂ := (PiLp.proj (𝕜 := ℂ) (p := 2) (β := fun _ : I => ℂ) i).restrictScalars ℝ
  have he (k : ℕ) (i j : I) (t : ℝ) :
      Z k t i j=proj i (((if k=0 then flow A t else A*flow A t) (y j)).1) := by
    by_cases hk : k=0 <;> simp only [Z,hk,if_true,if_false,flowMatrix,flowMatrixDeriv,physicalMatrix_entry] <;> rfl
  have hy (j : I) : ‖y j‖=1 := by simp [y,b]
  refine ⟨?_,?_,?_,?_⟩
  · intro k; by_cases hk : k=0 <;> simp [M,hk,norm_nonneg]
  · intro k hk i j
    simp_rw [he]
    by_cases h : k=0
    · simp only [h,if_true]
      exact ((proj i).continuous.comp (continuous_fst.comp
        ((flow_continuous A).clm_apply continuous_const))).continuousOn
    · simp only [h,if_false,ContinuousLinearMap.mul_apply]
      exact ((proj i).continuous.comp (continuous_fst.comp
        (A.continuous.comp ((flow_continuous A).clm_apply continuous_const)))).continuousOn
  · intro i j t
    simp_rw [he]
    simp only [Nat.one_ne_zero,if_true,if_false]
    let L := (proj i).comp (ContinuousLinearMap.fst ℝ E W)
    have hd := (flow_derivative A t).clm_apply (hasDerivAt_const t (y j))
    exact L.hasFDerivAt.comp_hasDerivAt t (by simpa only [map_zero,add_zero] using hd)
  · intro k hk i j t ht
    rw [he]
    have hcoord (F : (E×W) →L[ℝ] (E×W)) : ‖proj i ((F (y j)).1)‖≤‖F‖ :=
      (PiLp.norm_apply_le ((F (y j)).1) i).trans ((norm_fst_le _).trans ((F.le_opNorm _).trans_eq (by rw [hy,mul_one])))
    by_cases h : k=0
    · simp only [h,if_true,M,one_mul]
      exact (hcoord _).trans (flow_norm_le A t ht.le)
    · simp only [h,if_false,M]
      exact (hcoord _).trans ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (flow_norm_le A t ht.le) (norm_nonneg A)))

/-- Matrix convolution is literally the operator integral on each vector. -/
theorem matrix_forward_action (K X : ℝ → Mat) (hK : Continuous K) (hX : Continuous X)
    (t : ℝ) (ht : 0≤t) (v : E) :
    asOp (forwardMatrix K X t) v = ∫ s in 0..t,asOp (K (t-s)) (asOp (X s) v) := by
  let F : Mat →L[ℂ] E :=
    (ContinuousLinearMap.apply ℂ E v).comp asOp
  have hi : IntervalIntegrable (fun s => K s*X (t-s)) volume 0 t :=
    (hK.mul (hX.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 t
  change F (∫ s in 0..t,K s*X (t-s)) = _
  rw [←F.intervalIntegral_comp_comm hi]
  symm
  calc
    _ = ∫ s : ℝ in 0..t,(fun r => F (K r*X (t-r))) (t-s) := by
      apply intervalIntegral.integral_congr
      intro s _
      change _ = asOp (K (t-s)*X (t-(t-s))) v
      rw [show t-(t-s)=s by ring]
      simp only [TimeJet.timeJetToOp_apply,map_mul,ContinuousLinearMap.mul_apply]
    _ = _ := by rw [intervalIntegral.integral_comp_sub_left (fun r : ℝ => F (K r*X (t-r))) t,sub_self,sub_zero]

#print axioms matrix_flow_jets
#print axioms matrix_forward_action

end MZResidue.Bernstein
