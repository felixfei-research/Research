import CaflischEnergy
open scoped InnerProductSpace
namespace CaflischStokes
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem actual_common_space_influence (A B : Submodule ℝ H) (hAB : A ≤ B)
    (w wminus r gᵢ gⱼ : H) (hw : w ∈ A) (hwm : wminus-r ∈ A)
    (hgi : gᵢ ∈ A) (Vᵢ Vⱼ oldLoad : H →ₗ[ℝ] ℝ) (b : ℝ)
    (hwEq : ∀ v ∈ A, ⟪w,v⟫_ℝ = oldLoad v + b*Vⱼ v)
    (hwminusEq : ∀ v ∈ B, ⟪wminus,v⟫_ℝ = oldLoad v)
    (hVi : ∀ v ∈ A, Vᵢ v = ⟪gᵢ,v⟫_ℝ)
    (hVj : ∀ v ∈ A, Vⱼ v = ⟪gⱼ,v⟫_ℝ) (hloc : Vᵢ r = 0) :
    Vᵢ (w-wminus) = b*⟪gᵢ,gⱼ⟫_ℝ+⟪r,gᵢ⟫_ℝ := by
  have hh := hVi (w-(wminus-r)) (A.sub_mem hw hwm)
  rw [map_sub,map_sub,hloc,sub_zero,inner_sub_right,inner_sub_right] at hh
  rw [real_inner_comm w gᵢ,real_inner_comm wminus gᵢ,real_inner_comm r gᵢ,
    hwEq gᵢ hgi,hwminusEq gᵢ (hAB hgi),hVj gᵢ hgi,real_inner_comm gᵢ gⱼ] at hh
  rw [map_sub]
  linarith
end CaflischStokes
