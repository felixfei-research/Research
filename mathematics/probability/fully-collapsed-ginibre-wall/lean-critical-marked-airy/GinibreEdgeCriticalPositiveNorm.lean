import GinibreEdgeCriticalVariational

open scoped Real InnerProductSpace
namespace GinibreWall
noncomputable section

lemma edgePositive_norm_le_quad (D : BulkEnd) (C : ℝ) (hC : 0 < C)
    (hpos : ∀ x, 0 ≤ edgeQuad D x)
    (hsym : ∀ x y, ⟪x,D y⟫_ℂ = ⟪D x,y⟫_ℂ)
    (hbound : ∀ x, ‖D x‖ ≤ C*‖x‖) (x : BulkL2) :
    ‖D x‖^2 ≤ C*edgeQuad D x := by
  let y := D x
  let t := C⁻¹
  have hQbound : edgeQuad D y ≤ C*‖y‖^2 := by
    unfold edgeQuad
    calc
      _ ≤ ‖⟪y,D y⟫_ℂ‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ ‖y‖*‖D y‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖*(C*‖y‖) := mul_le_mul_of_nonneg_left (hbound y) (norm_nonneg _)
      _ = _ := by ring
  have hp := hpos (x-t • y)
  have hcross₁ : (⟪x,D y⟫_ℂ).re = ‖y‖^2 := by
    rw [hsym]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) y).symm
  have hcross₂ : (⟪y,D x⟫_ℂ).re = ‖y‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) y).symm
  have hExpand : edgeQuad D (x-t • y) =
      edgeQuad D x - 2*t*‖y‖^2 + t^2*edgeQuad D y := by
    unfold edgeQuad
    rw [map_sub,LinearMapClass.map_smul_of_tower]
    simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
    rw [inner_sub_left,inner_sub_right,inner_sub_right]
    simp only [Complex.sub_re,inner_smul_left,inner_smul_right]
    change (⟪x,D x⟫_ℂ).re - ((t:ℂ)*⟪x,D y⟫_ℂ).re -
      (((starRingEnd ℂ) (t:ℂ)*⟪y,D x⟫_ℂ).re -
        ((t:ℂ)*((starRingEnd ℂ) (t:ℂ)*⟪y,D y⟫_ℂ)).re) = _
    rw [show (starRingEnd ℂ) (t:ℂ) = (t:ℂ) from Complex.conj_ofReal t]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [hcross₁,hcross₂]
    ring
  rw [hExpand] at hp
  have hBB := mul_le_mul_of_nonneg_left hQbound (sq_nonneg t)
  have htc : t*C = 1 := inv_mul_cancel₀ hC.ne'
  have htcc : t^2 * C = t := by linear_combination t * htc
  have hS : t*‖y‖^2 ≤ edgeQuad D x := by
    nlinarith [congrArg (fun z : ℝ => z*‖y‖^2) htcc]
  have hF := mul_le_mul_of_nonneg_left hS hC.le
  have hct : C*t=1 := by rw [mul_comm,htc]
  rw [←mul_assoc,hct,one_mul] at hF
  exact hF

#print axioms edgePositive_norm_le_quad
end
end GinibreWall
