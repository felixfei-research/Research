import BaurPhysicalDiskAnnulusComparison
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 2400000

theorem baur_scaled_counterexample_all (k:ℕ) (hn:3≤k+1) (B:ℝ) (hB:0<B)
    (hFlux:(k+1:ℕ)≤B/(2*Real.pi)):
    ∀ᶠ α in 𝓝[>] (0:ℝ),
      0<α ∧ (volume:Measure ℂ).real (actualAnnulus (actualRadius B α) (actualRadius B (B/(2*Real.pi)+α)))=1 ∧
      baurPhysicalEigenvalue B (Ω:=actualAnnulus (actualRadius B α) (actualRadius B (B/(2*Real.pi)+α)))
        (isOpen_Ioo.preimage continuous_norm) (k+1) <
      baurPhysicalEigenvalue B (Ω:=actualGeneralDiskDomain B (B/(2*Real.pi))) isOpen_ball (k+1) := by
  let β:=B/(2*Real.pi)
  have hβ:0<β:=by dsimp [β];positivity
  let E:=baurLiteralModes (k+1) (b:=β) hFlux
  have hDisk:=baur_physical_disk_lower B hB k hβ (E.mode (Fin.last k)) (E.upper (Fin.last k)) (E.literal (Fin.last k))
  filter_upwards [baur_actual_annular_physical_family (k+1) hn B hB hFlux E (Fin.last k) (by simp)] with α hα
  obtain ⟨A,hα,hM,hE⟩:=hα
  have hL:=actual_radius_positive B α hB hα
  have hLU:=baur_radius_strict B hB hα.le (show α<β+α by linarith)
  obtain ⟨Z,hZ,hTrial⟩:=baur_generic_closed_trial B A hL hLU.le (B+2*B*E.value (Fin.last k)) hM hE
  have hUpper:=baur_physical_annulus_upper B hL hLU k _ Z hZ hTrial
  exact ⟨hα,actual_general_annular_unit_area B hB α hα.le,hUpper.trans_le hDisk⟩

def baurExplicitDiskEigen : ActualPositiveRadialEigen 2 3 1 where
  v:=baurKummer 2 1
  dv:=baurKummerDx 2 1
  ddv:=baurKummerDxx 2 1
  deriv_v:=fun x _=>baur_kummer_hasDerivAt 2 (by norm_num) le_rfl x
  deriv_dv:=fun x _=>baur_kummer_Dx_hasDerivAt 2 (by norm_num) le_rfl x
  ode:=fun x _=>baur_kummer_divergence_ODE 2 (by norm_num) le_rfl x
  cont_v:=(baur_kummer_contDiff_two 2 (by norm_num) le_rfl).continuous.continuousOn
  cont_dv:=(continuous_iff_continuousAt.mpr fun x=>(baur_kummer_Dx_hasDerivAt 2 (by norm_num) le_rfl x).continuousAt).continuousOn
  outer:=by rw [baur_kummer_parameter_one];norm_num
  nu_pos:=by norm_num
  origin:=baur_kummer_at_origin 2 1
  positive:=by intro x hx;rw [baur_kummer_parameter_one];norm_num;linarith [hx.2]

theorem baur_explicit_scaled_counterexample (B:ℝ) (hB:0<B):
    baurPhysicalEigenvalue B (Ω:=actualExplicitAnnulus B) (isOpen_Ioo.preimage continuous_norm) 3 <
      baurPhysicalEigenvalue B (Ω:=actualGeneralDiskDomain B 3) isOpen_ball 3 := by
  have hDisk:=baur_physical_disk_lower B hB 2 (show (0:ℝ)<3 by norm_num) baurExplicitDiskEigen le_rfl rfl
  have hL:=actual_radius_positive B a hB a_pos
  have hLU:=baur_radius_strict B hB a_pos.le (show a<b by unfold b;linarith)
  obtain ⟨Z,hZ,hTrial⟩:=baur_explicit_closed_trial B hB
  have hA:=baur_physical_annulus_upper B hL hLU 2 (3*B) Z hZ hTrial
  have hEq:B+2*B*1=3*B:=by ring
  rw [hEq] at hDisk
  exact hA.trans_le hDisk

#print axioms baur_scaled_counterexample_all
#print axioms baur_explicit_scaled_counterexample
end BaurAnnulus
