import SteklovAffinePhysicalForms
noncomputable section
open Set Metric
open scoped InnerProductSpace Topology
namespace SharpSteklov
set_option maxHeartbeats 2500000
theorem steklov_similarity_affine {r : ℝ} (hr : 0<r) (F : Plane≃ₜ Plane)
    (hF : ∀ x y,dist (F x) (F y)=r*dist x y) :
    ∃ U : Plane≃ₗᵢ[ℝ]Plane,∃ b : Plane, F=steklovAffineHomeo r hr.ne' U b := by
  let V : Plane→Plane := fun x=>r⁻¹ • (F x-F 0)
  have h0 : V 0=0:=by simp [V]
  have hN (x y : Plane) : ‖V x-V y‖=‖x-y‖ := by
    unfold V
    rw [←smul_sub,show F x-F 0-(F y-F 0)=F x-F y by abel,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),←dist_eq_norm,hF,dist_eq_norm]
    rw [←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
  have hNV (x : Plane) : ‖V x‖=‖x‖ := by simpa [h0] using hN x 0
  have hI (x y : Plane) : ⟪V x,V y⟫_ℝ=⟪x,y⟫_ℝ := by
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,hNV,hNV,hN]
  have hS : Function.Surjective V := by
    intro y
    refine ⟨F.symm (r • y+F 0),?_⟩
    unfold V
    rw [Homeomorph.apply_symm_apply,add_sub_cancel_right,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  let L : Plane→ₗᵢ[ℝ]Plane:=
    { toLinearMap :=
      { toFun:=V
        map_add':=by
          intro x y
          apply ext_inner_right ℝ
          intro z
          obtain ⟨w,rfl⟩:=hS z
          rw [hI,inner_add_left,inner_add_left,hI,hI]
        map_smul':=by
          intro c x
          apply ext_inner_right ℝ
          intro z
          obtain ⟨w,rfl⟩:=hS z
          change ⟪V (c • x),V w⟫_ℝ=⟪c • V x,V w⟫_ℝ
          rw [hI,real_inner_smul_left,real_inner_smul_left,hI] }
      norm_map':=hNV}
  let U:=LinearIsometryEquiv.ofSurjective L hS
  refine ⟨U,F 0,?_⟩
  apply Homeomorph.ext
  intro x
  change F x=r • (r⁻¹ • (F x-F 0))+F 0
  rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,sub_add_cancel]
#print axioms steklov_similarity_affine
end SharpSteklov
