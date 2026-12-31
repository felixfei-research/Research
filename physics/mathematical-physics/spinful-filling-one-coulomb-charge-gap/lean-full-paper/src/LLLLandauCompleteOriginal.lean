import LLLLandauSmoothCoreExact
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set Filter
open scoped BigOperators InnerProductSpace Topology
set_option maxHeartbeats 800000

theorem original_spinful_filling_one_complete_physical_theorem :
    (∀ m : ℕ,
      let a := physicalTorusMesh m
      let L := physicalTorusSide m
    DenseRange (landauInclusion L) ∧
    DenseRange (landauResolvent L) ∧
    Function.Injective (landauResolvent L) ∧
    (∀ x y : LandauL2 L, landauOperatorGraph L x y ↔
       ∀ w v : LandauL2 L, landauOperatorGraph L w v → ⟪w,y⟫_ℂ=⟪v,x⟫_ℂ) ∧
    (∀ x y : LandauL2 L, landauOperatorGraph L x y ↔ landauOperatorFormRelation L x y) ∧
    (∀ x y : LandauL2 L, landauOperatorGraph L x y → ‖x‖^2≤(⟪x,y⟫_ℂ).re) ∧
    (∀ x : LandauL2 L, landauOperatorGraph L x x ↔
       x∈Submodule.span ℂ (range (landauThetaLp (M:=m+1) a L))) ∧
    Orthonormal ℂ (landauThetaLp (M:=m+1) a L) ∧
    (∃ x : LandauL2 L, ‖x‖=1 ∧ landauOperatorGraph L x x) ∧
    (∀ v : Fin 2 → LandauL2 L, landauSpinEigenOne L v ↔
       ∃ c : spinOrb m → ℂ, ∀ s, v s=∑ i : Fin (m+1),c (i,s) • landauSpinOrbitalLp m a L i ∧
       (fun p=>landauSpinWave m a L c (p,s)) =ᵐ[landauSquareMeasure L] (v s : ℝ × ℝ → ℂ))) ∧
    (∀ m : ℕ, ∀ z : LandauAmbient (physicalTorusSide m),
      (z∈(landauSmoothCore (physicalTorusSide m)).topologicalClosure ∧ landauGraphEnergy z=‖z.1‖^2) ↔
        z∈landauGroundSubmodule (physicalTorusSide m)) ∧
    (∀ m N : ℕ, ∀ f : (Fin N → physicalSpinPoint) → ℂ,
      (f∈landauTensorWaveSpan m N (physicalTorusMesh m) (physicalTorusSide m) ∧ physicalAlternating f) ↔
        inPhysicalProjectedSector m N (physicalTorusMesh m) (physicalTorusSide m) f) ∧
    (    ∃ κ c : ℝ, 0<κ ∧ 0<c ∧ ∀ᶠ m : ℕ in atTop,
      let a := physicalTorusMesh m
      let L := physicalTorusSide m
      c ≤ actualLandauGroundEnergy m (m+2) a L + actualLandauGroundEnergy m m a L -
           2*actualLandauGroundEnergy m (m+1) a L ∧
      ∀ N : ℕ, N≤(m+1)*2 → 1≤|(N:ℝ)-((m:ℝ)+1)| →
        |(N:ℝ)-((m:ℝ)+1)|≤κ*((m:ℝ)+1) →
        c*|(N:ℝ)-((m:ℝ)+1)|≤actualLandauShiftedGround m N a L) := by
  refine ⟨actual_landau_square_whole_level,?_,?_,original_spinful_filling_one_coulomb_LLL_charge_gap⟩
  · intro m z
    obtain ⟨hL,ha,hd,hg,he,hA⟩ := actual_landau_square_parameters m
    exact landau_smooth_closure_ground_exact hL ha hd hg he z
  · intro m N f
    exact landau_full_fermionic_sector m N _ _ f

#print axioms original_spinful_filling_one_complete_physical_theorem
end
end LLLCharge
