import RobinBoundedTrialRatio
import RobinPlanarRigidSpectrum
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1100000
def boundedTrialUpper (M : ℝ) := 4*boundedTrialDerivMax/boundedTrialMassMin+72*M
theorem bounded_trial_Q_le (K : DiameterAlignedBody) {β M : ℝ} (hβ : 0≤β)
    (hM : 0≤M) (hRatio : β/alignedThickness K≤M) (a b : ℝ) :
    robinActualQ (alignedRobinCentered K) β (H1SmoothValue (alignedRobinRegion K)
      (alignedAxialFun (boundedTrialCombo a b)) (aligned_axial_smooth (bounded_trial_combo_smooth a b)))≤
      boundedTrialUpper M*‖H1Mass (alignedRobinRegion K) (H1SmoothValue (alignedRobinRegion K)
      (alignedAxialFun (boundedTrialCombo a b)) (aligned_axial_smooth (bounded_trial_combo_smooth a b)))‖^2 := by
  let g:=boundedTrialCombo a b
  have hg:=bounded_trial_combo_smooth a b
  have hS:=bounded_trial_combo_support a b
  have hZ : ∀ x∉Ioo (0:ℝ) 1,g x=0:=fun x hx=>hS x (fun h=>hx ⟨by linarith [h.1],by linarith [h.2]⟩)
  let m:=alignedThickness K
  have hm : 0<m:=(aligned_thickness_spec K).2.1
  let A:=∫ z,(alignedAxialFun g z)^2 ∂BulkMeasure (alignedRobinRegion K).carrier
  let B:=∫ x in Ioo (0:ℝ) 1,g x^2
  let C:=∫ x in Ioo (0:ℝ) 1,(deriv g x)^2
  have hA : m/4*B≤A:=aligned_axial_mass_lower K hg.continuous hS
  have hB : boundedTrialMassMin*(a^2+b^2)≤B:=bounded_trial_combo_mass_lower a b
  have hC : C≤boundedTrialDerivMax*(a^2+b^2):=bounded_trial_combo_deriv_upper a b
  have hD:=aligned_axial_kinetic_upper K hg
  have hS':=(aligned_axial_surface_upper K hg.continuous hS)
  have hQ:=aligned_axial_smooth_Q K β hg hZ
  have hQ' : robinActualQ (alignedRobinCentered K) β (H1SmoothValue (alignedRobinRegion K)
      (alignedAxialFun g) (aligned_axial_smooth hg))≤m*C+β*(18*B) := by
    rw [hQ]
    rw [aligned_axial_surface_readout K hg.continuous hZ] at hS'
    exact add_le_add hD (mul_le_mul_of_nonneg_left hS' hβ)
  rw [smooth_H1_mass_norm_sq]
  change _≤boundedTrialUpper M*A
  have hA0 : 0≤A:=integral_nonneg (fun _=>sq_nonneg _)
  have hB0 : 0≤B:=integral_nonneg (fun _=>sq_nonneg _)
  have hMM:=bounded_trial_mass_min_pos
  have hDM:=bounded_trial_deriv_max_nonneg
  have h1 : (m/4)*boundedTrialMassMin*(a^2+b^2)≤A := by
    calc
      _ = m/4*(boundedTrialMassMin*(a^2+b^2)):=by ring
      _≤ m/4*B := mul_le_mul_of_nonneg_left hB (by positivity)
      _≤ A:=hA
  have h2 : m*C≤(4*boundedTrialDerivMax/boundedTrialMassMin)*A := by
    calc
      m*C≤m*(boundedTrialDerivMax*(a^2+b^2)) := mul_le_mul_of_nonneg_left hC hm.le
      _=(4*boundedTrialDerivMax/boundedTrialMassMin)*((m/4)*boundedTrialMassMin*(a^2+b^2)) := by field_simp [hMM.ne']
      _≤_ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : β*(18*B)≤72*M*A := by
    have hR:=(div_le_iff₀ hm).mp hRatio
    calc
      β*(18*B)≤(M*m)*(18*B):=mul_le_mul_of_nonneg_right hR (by positivity)
      _=72*M*(m/4*B):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hA (by positivity)
  exact hQ'.trans (by unfold boundedTrialUpper; nlinarith only [h2,h3])
theorem bounded_trial_combo_H1_add (K : DiameterAlignedBody) (a b : ℝ) :
    H1SmoothValue (alignedRobinRegion K) (alignedAxialFun (boundedTrialCombo a b))
      (aligned_axial_smooth (bounded_trial_combo_smooth a b))=
      a•H1SmoothValue (alignedRobinRegion K) (alignedAxialFun (boundedTrialBump 0))
        (aligned_axial_smooth ((bounded_trial_bump_smooth 0).of_le (by norm_num)))+
      b•H1SmoothValue (alignedRobinRegion K) (alignedAxialFun (boundedTrialBump 1))
        (aligned_axial_smooth ((bounded_trial_bump_smooth 1).of_le (by norm_num))) := by
  let J:=alignedRobinRegion K
  let f:=alignedAxialFun (boundedTrialBump 0)
  let g:=alignedAxialFun (boundedTrialBump 1)
  have hf:=aligned_axial_smooth ((bounded_trial_bump_smooth 0).of_le (by norm_num))
  have hg:=aligned_axial_smooth ((bounded_trial_bump_smooth 1).of_le (by norm_num))
  apply Subtype.ext
  change regionJet J (a•f+b•g) (hf.const_smul a |>.add (hg.const_smul b))=a•regionJet J f hf+b•regionJet J g hg
  rw [regionJet_add J (a•f) (b•g) (hf.const_smul a) (hg.const_smul b),regionJet_smul J a f hf,regionJet_smul J b g hg]
theorem bounded_trial_actual_second_upper (K : DiameterAlignedBody) {β M : ℝ} (hβ : 0≤β) (hM : 0≤M)
    (hRatio : β/alignedThickness K≤M) : robinEigenvalue (alignedRobinCentered K) β 1≤boundedTrialUpper M := by
  have hE : 0≤boundedTrialUpper M:=by unfold boundedTrialUpper; exact add_nonneg (div_nonneg (mul_nonneg (by norm_num) bounded_trial_deriv_max_nonneg) bounded_trial_mass_min_pos.le) (mul_nonneg (by norm_num) hM)
  let U (i : Fin 2) := H1SmoothValue (alignedRobinRegion K) (alignedAxialFun (boundedTrialBump i))
    (aligned_axial_smooth ((bounded_trial_bump_smooth i).of_le (by norm_num)))
  apply robin_nonorthogonal_trial (alignedRobinCentered K) hβ 1 hE U
  · intro a ha hZ
    rw [Fin.sum_univ_two] at hZ
    have hEq:=bounded_trial_combo_H1_add K (a 0) (a 1)
    change _=a 0•U 0+a 1•U 1 at hEq
    rw [←hEq] at hZ
    have hMass : ‖H1Mass (alignedRobinRegion K) (H1SmoothValue (alignedRobinRegion K)
      (alignedAxialFun (boundedTrialCombo (a 0) (a 1))) (aligned_axial_smooth (bounded_trial_combo_smooth (a 0) (a 1))))‖^2=0 := by
      rw [hZ,map_zero,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0)]
    rw [smooth_H1_mass_norm_sq] at hMass
    have hL:=aligned_axial_mass_lower K (bounded_trial_combo_smooth (a 0) (a 1)).continuous (bounded_trial_combo_support (a 0) (a 1))
    rw [hMass] at hL
    have hB:=bounded_trial_combo_mass_lower (a 0) (a 1)
    have hm : 0<alignedThickness K/4:=div_pos (aligned_thickness_spec K).2.1 (by norm_num)
    have H := nonpos_of_mul_nonpos_right hL hm
    have H' : (a 0)^2+(a 1)^2≤0:=nonpos_of_mul_nonpos_right (hB.trans H) bounded_trial_mass_min_pos
    apply ha
    funext i
    fin_cases i
    · change a 0 = 0; nlinarith [sq_nonneg (a 1)]
    · change a 1 = 0; nlinarith [sq_nonneg (a 0)]
  · intro a
    rw [Fin.sum_univ_two]
    have hEq:=bounded_trial_combo_H1_add K (a 0) (a 1)
    change _=a 0•U 0+a 1•U 1 at hEq
    rw [←hEq]
    exact bounded_trial_Q_le K hβ hM hRatio _ _
#print axioms bounded_trial_Q_le
#print axioms bounded_trial_combo_H1_add
#print axioms bounded_trial_actual_second_upper
end RobinFull
