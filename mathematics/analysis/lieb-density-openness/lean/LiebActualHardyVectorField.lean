import LiebActualHardyRelativeCoordinates

/-! Positive epsilon centered radial vector field, with the
exact physical Cartesian divergence and square length, including
the reduced dimension factor N*(d+1). -/
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators ContDiff
namespace LiebFiniteSpinSewing
variable {N d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

def actualHardyField (ε:ℝ) (i:I) (x:X):ℝ :=
  actualCenteredCoordinate i x/(actualPhysicalRadiusSq x+ε)

def actualHardyFieldJet (ε:ℝ) (i:I) (x:X):ℝ :=
  (1-((N+1:ℕ):ℝ)⁻¹)/(actualPhysicalRadiusSq x+ε)-
    2*(actualCenteredCoordinate i x)^2/(actualPhysicalRadiusSq x+ε)^2

theorem actual_hardy_denominator_pos (ε:ℝ) (hε:0<ε) (x:X) : 0<actualPhysicalRadiusSq x+ε :=
  add_pos_of_nonneg_of_pos (actual_physical_radius_sq_nonnegative x) hε

theorem actual_hardy_field_smooth (ε:ℝ) (hε:0<ε) (i:I) : ContDiff ℝ ∞ (actualHardyField ε i : X→ℝ) := by
  unfold actualHardyField
  simp_rw [actual_centered_coordinate_CLM]
  exact (((PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin (d+1)=>ℝ) i.2).comp (actualPhysicalRelativeCLM i.1)).contDiff).div
    (actual_physical_radius_sq_smooth.add contDiff_const) (fun x=>ne_of_gt (actual_hardy_denominator_pos ε hε x))

theorem actual_hardy_field_line_jet (ε:ℝ) (hε:0<ε) (i:I) (Y:Fin N→E) (z:Fin d→ℝ) (t:ℝ) :
    HasDerivAt (fun s=>actualHardyField ε i (i.1.insertNth (i.2.insertNth s z) Y))
      (actualHardyFieldJet ε i (i.1.insertNth (i.2.insertNth t z) Y)) t := by
  let x:X:=i.1.insertNth (i.2.insertNth t z) Y
  have hr:=actual_centered_coordinate_line_derivative i i Y z t
  have hR:=actual_radius_sq_exact_centered_jet i Y z t
  rw [actual_centered_coordinate_direction,if_pos rfl,if_pos rfl] at hr
  have hD:=hr.div (hR.add_const ε) (ne_of_gt (actual_hardy_denominator_pos ε hε x))
  unfold actualHardyFieldJet
  convert hD using 1
  · field_simp [ne_of_gt (actual_hardy_denominator_pos ε hε x)]


theorem actual_hardy_field_jet_continuous (ε:ℝ) (hε:0<ε) (i:I) : Continuous (actualHardyFieldJet ε i : X→ℝ) := by
  have hR : Continuous (fun x:X=>actualPhysicalRadiusSq x+ε) := actual_physical_radius_sq_smooth.continuous.add continuous_const
  have hr: Continuous (actualCenteredCoordinate i : X→ℝ) := by
    change Continuous (fun x:X=>actualCenteredCoordinate i x)
    simp_rw [actual_centered_coordinate_CLM]
    exact ((PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin (d+1)=>ℝ) i.2).comp (actualPhysicalRelativeCLM i.1)).continuous
  unfold actualHardyFieldJet
  exact (continuous_const.div hR (fun x=>ne_of_gt (actual_hardy_denominator_pos ε hε x))).sub
    ((continuous_const.mul (hr.pow 2)).div (hR.pow 2) (fun x=>pow_ne_zero _ (ne_of_gt (actual_hardy_denominator_pos ε hε x))))

theorem actual_hardy_divergence (ε:ℝ) (x:X) :
    (∑ i:I,actualHardyFieldJet ε i x)=
      ((N*(d+1):ℕ):ℝ)/(actualPhysicalRadiusSq x+ε)-
        2*actualPhysicalRadiusSq x/(actualPhysicalRadiusSq x+ε)^2 := by
  unfold actualHardyFieldJet
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,←Finset.sum_div,←Finset.mul_sum,actual_centered_coordinate_radius_sq]
  push_cast
  field_simp
  ring

theorem actual_hardy_divergence_lower (ε:ℝ) (hε:0<ε) (x:X) :
    (((N*(d+1):ℕ):ℝ)-2)/(actualPhysicalRadiusSq x+ε)≤∑ i:I,actualHardyFieldJet ε i x := by
  rw [actual_hardy_divergence]
  have hD:=actual_hardy_denominator_pos ε hε x
  apply (le_sub_iff_add_le).mpr
  field_simp [ne_of_gt hD]
  nlinarith only [sq_nonneg (actualPhysicalRadiusSq x+ε),hε,actual_physical_radius_sq_nonnegative x]

theorem actual_hardy_field_square_sum (ε:ℝ) (hε:0<ε) (x:X) :
    (∑ i:I,(actualHardyField ε i x)^2)≤(actualPhysicalRadiusSq x+ε)⁻¹ := by
  unfold actualHardyField
  simp_rw [div_pow]
  rw [←Finset.sum_div,actual_centered_coordinate_radius_sq]
  have hD:=actual_hardy_denominator_pos ε hε x
  apply (div_le_iff₀ (sq_pos_of_pos hD)).mpr
  rw [inv_mul_eq_div,pow_two, mul_div_cancel_left₀ _ (ne_of_gt hD)]
  linarith

#print axioms actual_hardy_denominator_pos
#print axioms actual_hardy_field_smooth
#print axioms actual_hardy_field_line_jet
#print axioms actual_hardy_field_jet_continuous
#print axioms actual_hardy_divergence
#print axioms actual_hardy_divergence_lower
#print axioms actual_hardy_field_square_sum
end LiebFiniteSpinSewing
