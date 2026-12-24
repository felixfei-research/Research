import BOActualBlaschkeShift

/-! Exact codimension-one range of the rational Blaschke isometry.
The orthogonal complement is the actual normalized Hardy kernel
because its adjoint nullspace equals the shift adjoint eigenspace;
cyclicity of the unilateral basis is the only totality input. -/
set_option maxHeartbeats 2200000
noncomputable section
open ContinuousLinearMap
open scoped ComplexConjugate
namespace BOActual
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem actual_blaschke_denom_surjective (S:H→L[ℂ]H) (b:ℂ) (hS:∀ x,‖S x‖=‖x‖) (hb:‖b‖<1):
    Function.Surjective (actualBlaschkeDenom S b) := by
  intro x
  refine ⟨Ring.inverse (actualBlaschkeDenom S b) x,?_⟩
  exact congrArg (fun f:H→L[ℂ]H=>f x)
    (Ring.mul_inverse_cancel _ (actual_blaschke_denom_unit S b hS hb))

theorem actual_blaschke_composition_identity (S:H→L[ℂ]H) (b:ℂ) (hS:∀ x,‖S x‖=‖x‖) (hb:‖b‖<1) (x:H):
    actualBlaschkeShift S b (actualBlaschkeDenom S b x)=S x-conj b • x := by
  have h:=congrArg (fun f:H→L[ℂ]H=>f x) (actual_blaschke_shift_mul_denom S b hS hb)
  exact h

theorem actual_blaschke_adjoint_kernel_iff (S:H→L[ℂ]H) (b:ℂ) (hS:∀ x,‖S x‖=‖x‖) (hb:‖b‖<1)
    (y:H): (actualBlaschkeShift S b).adjoint y=0 ↔ S.adjoint y=b • y := by
  let B:=actualBlaschkeShift S b
  let D:=actualBlaschkeDenom S b
  have hPair x:inner ℂ (B.adjoint y) (D x)=inner ℂ (S.adjoint y) x-conj b*inner ℂ y x := by
    rw [B.adjoint_inner_left,actual_blaschke_composition_identity S b hS hb x,inner_sub_right,
      inner_smul_right,S.adjoint_inner_left]
  constructor
  · intro h
    apply ext_inner_right ℂ
    intro x
    have he:=hPair x
    change B.adjoint y=0 at h
    rw [h,inner_zero_left] at he
    rw [inner_smul_left]
    exact sub_eq_zero.mp he.symm
  · intro h
    apply ext_inner_right ℂ
    intro x
    obtain ⟨t,rfl⟩:=actual_blaschke_denom_surjective S b hS hb x
    change inner ℂ (B.adjoint y) (D t)=inner ℂ 0 (D t)
    rw [hPair,h,inner_smul_left,inner_zero_left,sub_self]

theorem actual_blaschke_adjoint_left_inverse (S:H→L[ℂ]H) (b:ℂ)
    (hS:∀ x,‖S x‖=‖x‖) (hb:‖b‖<1) (x:H):
    (actualBlaschkeShift S b).adjoint (actualBlaschkeShift S b x)=x := by
  have h:=(ContinuousLinearMap.norm_map_iff_adjoint_comp_self (actualBlaschkeShift S b)).mp
    (actual_blaschke_shift_isometry S b hS hb)
  exact congrArg (fun f:H→L[ℂ]H=>f x) h

theorem actual_blaschke_kernel_orthogonal (S:H→L[ℂ]H) (e:H) (b:ℂ)
    (hS:∀ x,‖S x‖=‖x‖) (hS':∀ x,S.adjoint (S x)=x)
    (he:‖e‖=1) (hOrth:S.adjoint e=0) (hb:‖b‖<1):
    (actualBlaschkeShift S b).adjoint (actualHardyKernel S e b)=0 :=
  (actual_blaschke_adjoint_kernel_iff S b hS hb _).mpr
    (actual_hardy_kernel_shift_adjoint_eigen S e b hS hS' he hOrth hb)

theorem actual_blaschke_codim_one_decomposition (S:H→L[ℂ]H) (e:H) (b:ℂ)
    (hS:∀ x,‖S x‖=‖x‖) (hS':∀ x,S.adjoint (S x)=x)
    (he:‖e‖=1) (hOrth:S.adjoint e=0) (hb:‖b‖<1)
    (hTotal:∀ z:H,(∀ n,inner ℂ (actualShiftBasis S e n) z=0)→z=0) (x:H):
    x=actualPair x (actualHardyKernel S e b) • actualHardyKernel S e b+
      actualBlaschkeShift S b ((actualBlaschkeShift S b).adjoint x) := by
  let B:=actualBlaschkeShift S b
  let k:=actualHardyKernel S e b
  let c:ℂ:=actualHardyNormalization b
  let q:=x-B (B.adjoint x)
  have hQ:B.adjoint q=0:=by
    unfold q
    rw [map_sub,actual_blaschke_adjoint_left_inverse S b hS hb,sub_self]
  have hEig:S.adjoint q=b • q:=(actual_blaschke_adjoint_kernel_iff S b hS hb q).mp hQ
  have hLine:q=inner ℂ e q • actualRawHardyKernel S e b:=
    actual_shift_adjoint_eigenspace_line S e q b hS hS' he hOrth hb hTotal hEig
  have hc:c≠0:=Complex.ofReal_ne_zero.mpr (actual_hardy_normalization_pos b hb).ne'
  let r:=inner ℂ e q/c
  have hLine':q=r • k:=by
    rw [hLine]
    change inner ℂ e q • actualRawHardyKernel S e b=r • (c • actualRawHardyKernel S e b)
    rw [smul_smul]
    have hr:r*c=inner ℂ e q:=by unfold r;field_simp
    rw [hr]
  have hk:‖k‖=1:=actual_hardy_kernel_norm S e b hS he hOrth hb
  have hkOrth:B.adjoint k=0:=actual_blaschke_kernel_orthogonal S e b hS hS' he hOrth hb
  have hPair:actualPair x k=r:=by
    have h0:inner ℂ k q=inner ℂ k x:=by
      unfold q
      rw [inner_sub_right,←B.adjoint_inner_left,hkOrth,inner_zero_left,sub_zero]
    unfold actualPair
    rw [←h0,hLine',inner_smul_right,inner_self_eq_norm_sq_to_K,hk]
    norm_num
  change x=actualPair x k • k+B (B.adjoint x)
  rw [hPair,←hLine']
  dsimp [q]
  abel

#print axioms BOActual.actual_blaschke_denom_surjective
#print axioms BOActual.actual_blaschke_composition_identity
#print axioms BOActual.actual_blaschke_adjoint_kernel_iff
#print axioms BOActual.actual_blaschke_adjoint_left_inverse
#print axioms BOActual.actual_blaschke_kernel_orthogonal
#print axioms BOActual.actual_blaschke_codim_one_decomposition
end BOActual
