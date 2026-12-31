import LLLLandauOperatorForm
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set
open scoped InnerProductSpace Topology
set_option maxHeartbeats 800000

theorem landau_ground_is_eigen_one {L : ℝ} (hL : 0≤L) (z : landauGroundSubmodule L) :
    landauOperatorGraph L (landauGroundValue L z) (landauGroundValue L z) := by
  have hz := landau_ground_mem.mp z.2
  have hw : (landauHilbertEquiv L).symm z.1 ∈ landauFormSpace L := by
    change landauHilbertEquiv L ((landauHilbertEquiv L).symm z.1) ∈ landauH1Submodule L
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hz.1
  let w : landauFormSpace L := ⟨_,hw⟩
  have E : landauFormClass w=z.1 := (landauHilbertEquiv L).apply_symm_apply _
  have J : landauInclusion L w=landauGroundValue L z := congrArg Prod.fst E
  apply (landau_operator_matches_form L _ _).mpr
  refine ⟨w,J,?_⟩
  intro v
  rw [landau_form_polarized hL,J,E,hz.2,inner_zero_right,add_zero]

theorem landau_eigen_one_iff_ground {L : ℝ} (hL : 0≤L) (x : LandauL2 L) :
    landauOperatorGraph L x x ↔ x ∈ LinearMap.range (landauGroundValue L) := by
  constructor
  · exact landau_eigen_one_is_ground hL
  · rintro ⟨z,rfl⟩
    exact landau_ground_is_eigen_one hL z

theorem landau_eigen_one_iff_theta_span {M : ℕ} [NeZero M] {a L : ℝ}
    (hL : 1≤L) (ha : 0<a) (hd : a*L=2*Real.pi) (hgrid : (M:ℝ)*a=L)
    (harea : (M:ℝ)*a^2=2*Real.pi) (x : LandauL2 L) :
    landauOperatorGraph L x x ↔ x ∈ Submodule.span ℂ (range (landauThetaLp (M:=M) a L)) := by
  rw [landau_eigen_one_iff_ground (by linarith : 0≤L),LinearMap.range_eq_map,
      ← landau_theta_ground_span hL ha hd hgrid harea,Submodule.map_span]
  have E : (landauGroundValue L : landauGroundSubmodule L → LandauL2 L) ''
      range (landauThetaGround hL hd hgrid) = range (landauThetaLp (M:=M) a L) := by
    rw [← Set.range_comp]
    rfl
  rw [E]

theorem landau_spectral_bottom_one {M : ℕ} [NeZero M] {a L : ℝ}
    (hL : 1≤L) (ha : 0<a) (hd : a*L=2*Real.pi) (hgrid : (M:ℝ)*a=L)
    (harea : (M:ℝ)*a^2=2*Real.pi) :
    (∀ x y : LandauL2 L,landauOperatorGraph L x y → ‖x‖^2≤(⟪x,y⟫_ℂ).re) ∧
    ∃ x : LandauL2 L, ‖x‖=1 ∧ landauOperatorGraph L x x := by
  refine ⟨fun x y h=>landau_operator_form_lower (by linarith) h,?_⟩
  let u : ZMod M := 0
  exact ⟨landauThetaLp a L u,(landau_thetaLp_orthonormal hL ha hd hgrid harea).norm_eq_one u,
    (landau_eigen_one_iff_theta_span hL ha hd hgrid harea _).mpr
      (Submodule.subset_span ⟨u,rfl⟩)⟩

#print axioms landau_ground_is_eigen_one
#print axioms landau_eigen_one_iff_theta_span
#print axioms landau_spectral_bottom_one
end
end LLLCharge
