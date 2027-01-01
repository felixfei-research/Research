import RobinThinTrialBump
import RobinAxialMultiplier
import RobinThinCoareaUpper
import RobinFirstRayleighActual
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open RobinThin
set_option maxHeartbeats 1000000
def thinTrialAxialEnergy (k : ℕ) (D : ℝ) (hD : 0<D) : ℝ :=
  (∫ x,thinAxialWeight k D x*(deriv (thinTrialBump D hD) x)^2)/(∫ x,thinAxialWeight k D x*(thinTrialBump D hD x)^2)
theorem thin_trial_axial_energy_nonneg (k : ℕ) {D : ℝ} (hD : 0<D) :
    0≤thinTrialAxialEnergy k D hD := by
  unfold thinTrialAxialEnergy
  exact div_nonneg (integral_nonneg fun x=>mul_nonneg (thin_axial_weight_nonneg k hD x) (sq_nonneg _))
    (thin_trial_bump_mass_pos k hD).le
theorem thin_trial_surface_upper (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) :
    (∫ z,(thinTrialBump D hD (z 0))^2 ∂surfaceMeasure (thinPhysicalCentered k D ε hD hε))≤
      thinSlopeConstant D ε*(RobinGap.ratio (k+2) (3/40)/ε)*
        (∫ z in (thinPhysicalRegion k D ε hD hε).carrier,(thinTrialBump D hD (z 0))^2) := by
  let g:ℝ→ℝ:=thinTrialBump D hD
  have hg : Continuous g := (thin_trial_bump_diff D hD).continuous
  let F:=fun z : Point (k+3)=>g (z 0)^2
  have hF : Continuous F:=(hg.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous).pow 2
  have hEnd (z : Point (k+3)) (hz : |z 0|=D/2) : F z=0 := by
    have H : g (z 0)=0 := by
      by_contra h
      have hp:=thin_trial_bump_support D hD h
      have hh : 0<z 0:=by linarith [hp.1]
      rw [abs_of_pos hh] at hz
      linarith [hp.2]
    simp [F,H]
  let q:=RobinGap.ratio (k+2) (3/40)/ε
  have H:=thin_coarea_surface_upper k hD hε hF (fun z=>sq_nonneg _) hEnd
  have hI:=thin_slice_surface_readout_integrable k hD hε hF
  have hI' := (thin_axial_bulk_readout_integrable k hD (hg.pow 2)).const_mul (q*ε^(k+2))
  have hBound (x : ℝ) : thinSliceSurfaceReadout k D ε hD hε F x≤q*ε^(k+2)*(thinAxialWeight k D x*g x^2) := by
    rw [show thinSliceSurfaceReadout k D ε hD hε F x=
        (RobinGap.ratio (k+2) (shape D x)/ε)*(ε^(k+2)*thinAxialWeight k D x*g x^2)
         from thin_axial_surface_readout k hD hε (fun x=>g x^2) x]
    by_cases hx : g x=0
    · simp [hx]
    · have hs:=thin_trial_bump_support D hD hx
      have hx' : |x|<D/2 := by rw [abs_lt]; constructor <;> linarith [hs.1,hs.2]
      have hA:=shape_bounds hD hx'.le
      have hP:=shape_trial hD hs.1.le
      have hr:= (RobinGap.ratio_strictAntiOn (k+2:ℝ)).antitoneOn (by constructor <;> norm_num) hA hP
      have hr' := div_le_div_of_nonneg_right hr hε.le
      calc
        _≤q*(ε^(k+2)*thinAxialWeight k D x*g x^2) :=
          mul_le_mul_of_nonneg_right hr' (mul_nonneg (mul_nonneg (pow_nonneg hε.le _) (thin_axial_weight_nonneg k hD x)) (sq_nonneg _))
        _=_:=by ring
  have hM := integral_mono hI hI' hBound
  rw [integral_const_mul] at hM
  have hz := H.trans (mul_le_mul_of_nonneg_left hM ((zero_le_one : (0:ℝ)≤1).trans (thin_slope_constant_ge D ε)))
  have hm:=thin_axial_bulk_integral k hD hε (hg.pow 2)
  change (∫ z in (thinPhysicalRegion k D ε hD hε).carrier,g (z 0)^2)=ε^(k+2)*(∫ x,thinAxialWeight k D x*g x^2) at hm
  rw [hm]
  convert hz using 1 <;> ring
theorem thin_trial_mass_grad (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) :
    let K:=thinPhysicalCentered k D ε hD hε
    let g:ℝ→ℝ:=thinTrialBump D hD
    let f:=fun z : Point (k+3)=>g (z 0)
    let hf : ContDiff ℝ 1 f:=((thin_trial_bump_diff D hD).of_le (by simp)).comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).contDiff
    let u:=H1SmoothValue K.region f hf
    0<‖H1Mass K.region u‖^2 ∧
      (∑ i : Fin (k+3),‖partialMap K.region.carrier i u.val‖^2)=thinTrialAxialEnergy k D hD*‖H1Mass K.region u‖^2 := by
  let K:=thinPhysicalCentered k D ε hD hε
  let g:ℝ→ℝ:=thinTrialBump D hD
  let f:=fun z : Point (k+3)=>g (z 0)
  have hg : ContDiff ℝ 1 g:=(thin_trial_bump_diff D hD).of_le (by simp)
  have hf : ContDiff ℝ 1 f:=hg.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).contDiff
  let u:=H1SmoothValue K.region f hf
  change 0<‖H1Mass K.region u‖^2 ∧ _
  have hm : ‖H1Mass K.region u‖^2=ε^(k+2)*(∫ x,thinAxialWeight k D x*g x^2) := by
    rw [smooth_H1_mass_norm_sq K.region hf]
    exact thin_axial_bulk_integral k hD hε (hg.continuous.pow 2)
  have hpos:=thin_trial_bump_mass_pos k hD
  refine ⟨by rw [hm]; exact mul_pos (pow_pos hε _) hpos,?_⟩
  have hG (i : Fin (k+3)) : ‖partialMap K.region.carrier i u.val‖^2=
      ∫ z in K.region.carrier,(if i=0 then deriv g (z 0) else 0)^2 := by
    rw [smooth_H1_partial_norm_sq K.region hf]
    change (∫ z in K.region.carrier,(bulkPartial i (fun z=>g (z 0)) z)^2)=_
    simp_rw [bulk_partial_axial 0 i hg]
  change (∑ i : Fin (k+3),‖partialMap K.region.carrier i u.val‖^2)=thinTrialAxialEnergy k D hD*‖H1Mass K.region u‖^2
  simp_rw [hG]
  rw [Fin.sum_univ_succ]
  simp only [if_true,Fin.succ_ne_zero,if_false,zero_pow (by decide : (2:ℕ)≠0),integral_zero,Finset.sum_const_zero,add_zero]
  have hgd : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  change (∫ z in (thinPhysicalRegion k D ε hD hε).carrier,(deriv g (z 0))^2)=_
  rw [thin_axial_bulk_integral k hD hε (hgd.pow 2),hm]
  unfold thinTrialAxialEnergy
  field_simp
  ring
#print axioms thin_trial_axial_energy_nonneg
#print axioms thin_trial_surface_upper
#print axioms thin_trial_mass_grad
end RobinFull
