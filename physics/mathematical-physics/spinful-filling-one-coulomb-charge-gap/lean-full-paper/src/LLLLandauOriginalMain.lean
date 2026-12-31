import LLLLandauTensorActual
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set Filter
open scoped BigOperators InnerProductSpace Topology
set_option maxHeartbeats 800000

/-- Physical fixed-particle Coulomb energy in the full tensor of the actual
lowest magnetic eigenspace, antisymmetrized with both spin components. -/
def actualLandauEnergyValues (m N : ℕ) (a L : ℝ) : Set ℝ :=
  {E | ∃ f : (Fin N → physicalSpinPoint) → ℂ,
    f ∈ landauTensorWaveSpan m N a L ∧ physicalAlternating f ∧
    physicalNormSq L f = 1 ∧ E=physicalSquareFourierEnergy a L f}

def actualLandauGroundEnergy (m N : ℕ) (a L : ℝ) : ℝ :=
  sInf (actualLandauEnergyValues m N a L)

def actualLandauShiftedGround (m N : ℕ) (a L : ℝ) : ℝ :=
  actualLandauGroundEnergy m N a L -
      physicalScalarCoefficient a m*(N:ℝ)^2+classicalPairSelfCoefficient a m*(N:ℝ)

theorem actual_landau_energy_values_eq (m N : ℕ) (a L : ℝ) :
    actualLandauEnergyValues m N a L=physicalEnergyValues m N a L := by
  ext E
  constructor
  · rintro ⟨f,hf,hA,H,E⟩
    exact ⟨f,(landau_full_fermionic_sector m N a L f).mp ⟨hf,hA⟩,H,E⟩
  · rintro ⟨f,hf,H,E⟩
    obtain ⟨h,hA⟩ := (landau_full_fermionic_sector m N a L f).mpr hf
    exact ⟨f,h,hA,H,E⟩

theorem actual_landau_ground_eq (m N : ℕ) (a L : ℝ) :
    actualLandauGroundEnergy m N a L=entirePhysicalGroundEnergy m N a L := by
  unfold actualLandauGroundEnergy entirePhysicalGroundEnergy
  rw [actual_landau_energy_values_eq]

theorem actual_landau_shifted_eq (m N : ℕ) (a L : ℝ) :
    actualLandauShiftedGround m N a L=physicalShiftedGroundForm m N a L := by
  unfold actualLandauShiftedGround physicalShiftedGroundForm
  rw [actual_landau_ground_eq]

theorem actual_landau_square_parameters (m : ℕ) :
    let a := physicalTorusMesh m
    let L := physicalTorusSide m
    1≤L ∧ 0<a ∧ a*L=2*Real.pi ∧ ((m+1:ℕ):ℝ)*a=L ∧
      ((m+1:ℕ):ℝ)*a^2=2*Real.pi ∧ L^2=2*Real.pi*((m+1:ℕ):ℝ) := by
  obtain ⟨ha,hg,he⟩ := physical_torus_geometry m
  have hL : 1≤physicalTorusSide m := by
    unfold physicalTorusSide
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    nlinarith [Real.pi_gt_three]
  have hdual : physicalTorusMesh m*physicalTorusSide m=2*Real.pi := by nlinarith [congrArg (fun t=>physicalTorusMesh m*t) hg]
  have hA : physicalTorusSide m^2=2*Real.pi*((m:ℝ)+1) := Real.sq_sqrt (by positivity)
  simpa using (show 1≤physicalTorusSide m ∧ 0<physicalTorusMesh m ∧
    physicalTorusMesh m*physicalTorusSide m=2*Real.pi ∧
    ((m:ℝ)+1)*physicalTorusMesh m=physicalTorusSide m ∧
    ((m:ℝ)+1)*physicalTorusMesh m^2=2*Real.pi ∧
    physicalTorusSide m^2=2*Real.pi*((m:ℝ)+1) from ⟨hL,ha,hdual,hg,he,hA⟩)

/-- Complete physical one-particle realization: the lower-bounded closed
magnetic Laplacian is densely defined and equals its adjoint graph, with
the entire lowest level precisely the normalized theta family. -/
theorem actual_landau_square_whole_level (m : ℕ) :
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
       (fun p=>landauSpinWave m a L c (p,s)) =ᵐ[landauSquareMeasure L] (v s : ℝ × ℝ → ℂ)) := by
  obtain ⟨hL,ha,hd,hg,he,hA⟩ := actual_landau_square_parameters m
  have hp : 0<physicalTorusSide m := by linarith
  refine ⟨landau_inclusion_dense hp hA,landau_resolvent_dense hp hA,
    landau_resolvent_injective hp hA,landau_operator_selfadjoint_graph _,
    landau_operator_matches_form _,?_,?_,?_,?_,?_⟩
  · exact (landau_spectral_bottom_one hL ha hd hg he).1
  · exact landau_eigen_one_iff_theta_span hL ha hd hg he
  · exact landau_thetaLp_orthonormal hL ha hd hg he
  · exact (landau_spectral_bottom_one hL ha hd hg he).2
  · exact landau_spin_all_actual_waves m hL ha hd hg he

/-- Literal full theorem of the original paper, with actual spectral
realization and full antisymmetric tensor sector rather than an assumed
basis condition, including the shifted linear doping conclusion. -/
theorem original_spinful_filling_one_coulomb_LLL_charge_gap :
    ∃ κ c : ℝ, 0<κ ∧ 0<c ∧ ∀ᶠ m : ℕ in atTop,
      let a := physicalTorusMesh m
      let L := physicalTorusSide m
      c ≤ actualLandauGroundEnergy m (m+2) a L + actualLandauGroundEnergy m m a L -
           2*actualLandauGroundEnergy m (m+1) a L ∧
      ∀ N : ℕ, N≤(m+1)*2 → 1≤|(N:ℝ)-((m:ℝ)+1)| →
        |(N:ℝ)-((m:ℝ)+1)|≤κ*((m:ℝ)+1) →
        c*|(N:ℝ)-((m:ℝ)+1)|≤actualLandauShiftedGround m N a L := by
  obtain ⟨κ,c,hκ,hc,H⟩ := literal_square_torus_filling_one_all_spin_activation
  refine ⟨κ,c,hκ,hc,?_⟩
  filter_upwards [H] with m hm
  simpa only [actual_landau_ground_eq,actual_landau_shifted_eq] using hm

#print axioms actual_landau_energy_values_eq
#print axioms actual_landau_square_whole_level
#print axioms original_spinful_filling_one_coulomb_LLL_charge_gap
end
end LLLCharge
