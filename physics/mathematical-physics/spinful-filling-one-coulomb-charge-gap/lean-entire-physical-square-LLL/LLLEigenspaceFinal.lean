import LLLEigenspaceGap
import LLLEigenspaceChartRows

namespace LLLCharge
noncomputable section
open Filter
open scoped Topology

/-- Physical chart in the original Périce labels before residue centering. -/
def rotatedPericeSpinBasis (m : ℕ) (a L : ℝ) (u : spinOrb m)
    (x : physicalSpinPoint) : ℂ :=
  if u.2=x.2 then star (periceBasis a L u.1.val x.1.2 (-x.1.1)) else 0

theorem spin_basis_identifies_with_perice_full_family {m : ℕ} {a L : ℝ}
    (hgrid : ((m:ℝ)+1)*a=L) :
    thetaSpinBasis m a L = rotatedPericeSpinBasis m a L := by
  funext u x
  have hgrid' : ((m+1:ℕ):ℝ)*a=L := by exact_mod_cast hgrid
  unfold thetaSpinBasis rotatedPericeSpinBasis
  have E := centered_theta_is_perice_full_basis hgrid' (u.1:ZMod (m+1)) x.1.1 x.1.2
  rw [E]
  rfl

theorem actual_fermion_sector_in_perice_complete_basis {m N : ℕ} {a L : ℝ}
    (hgrid : ((m:ℝ)+1)*a=L) (f : (Fin N → physicalSpinPoint) → ℂ) :
    inPhysicalProjectedSector m N a L f ↔
      f ∈ Set.range (tensorSynthesis (I:=Fin N) (rotatedPericeSpinBasis m a L)) ∧
        physicalAlternating f := by
  simp [inPhysicalProjectedSector,spin_basis_identifies_with_perice_full_family hgrid]

def physicalTorusSide (m : ℕ) := Real.sqrt (2*Real.pi*((m:ℝ)+1))
def physicalTorusMesh (m : ℕ) := physicalTorusSide m / ((m:ℝ)+1)

theorem physical_torus_geometry (m : ℕ) :
    0<physicalTorusMesh m ∧ ((m:ℝ)+1)*physicalTorusMesh m=physicalTorusSide m ∧
    ((m:ℝ)+1)*(physicalTorusMesh m)^2=2*Real.pi := by
  have hm : 0<(m:ℝ)+1 := by positivity
  have hsq : (physicalTorusSide m)^2 = 2*Real.pi*((m:ℝ)+1) :=
    Real.sq_sqrt (by positivity)
  have hg : 0<physicalTorusSide m := Real.sqrt_pos.mpr (by positivity)
  unfold physicalTorusMesh
  refine ⟨div_pos hg hm,?_ ,?_⟩
  · field_simp
  · rw [div_pow,hsq]
    field_simp

theorem literal_square_torus_filling_one_all_spin_activation :
    ∃ κ c : ℝ, 0<κ ∧ 0<c ∧ ∀ᶠ m : ℕ in atTop,
      let a := physicalTorusMesh m
      let L := physicalTorusSide m
      c ≤ entirePhysicalGroundEnergy m (m+2) a L + entirePhysicalGroundEnergy m m a L -
           2*entirePhysicalGroundEnergy m (m+1) a L ∧
      ∀ N : ℕ, N≤(m+1)*2 → 1≤|(N:ℝ)-((m:ℝ)+1)| →
        |(N:ℝ)-((m:ℝ)+1)|≤κ*((m:ℝ)+1) →
        c*|(N:ℝ)-((m:ℝ)+1)|≤physicalShiftedGroundForm m N a L := by
  obtain ⟨κ,c,hκ,hc,H⟩ := actual_entire_physical_square_LLL_gap_and_linear_doping
  refine ⟨κ,c,hκ,hc,?_⟩
  have D : ∀ᶠ m : ℕ in atTop, 2*Real.pi≤(m:ℝ)+1 := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*Real.pi)] with m hm
    linarith
  filter_upwards [H,D] with m K hm
  obtain ⟨ha,hgrid,harea⟩ := physical_torus_geometry m
  have hL : 1≤physicalTorusSide m := by
    unfold physicalTorusSide
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    nlinarith [Real.pi_gt_three]
  have ha1 : physicalTorusMesh m≤1 := by
    by_contra! hcontra
    have M : 0<(m:ℝ)+1 := by positivity
    have E := mul_lt_mul_of_pos_left (show (1:ℝ)^2<(physicalTorusMesh m)^2 by nlinarith) M
    rw [harea] at E
    linarith
  exact K _ _ ha ha1 hL hgrid harea (actual_squareChartRows m hL)

#print axioms literal_square_torus_filling_one_all_spin_activation

end
end LLLCharge
