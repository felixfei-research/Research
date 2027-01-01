import RobinThinTrialEnergy
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open RobinThin
set_option maxHeartbeats 900000
theorem thin_ground_trial_upper (k : ℕ) {D β : ℝ} (hD : 0<D) (hβ : 0<β) :
    ∃ C : ℝ,0≤C ∧ ∀ ε b (hε : 0<ε),ε≤1→0≤b→b≤2*β→
      robinEigenvalue (thinPhysicalCentered k D ε hD hε) b 0≤
        b/ε*RobinGap.ratio (k+2) (3/40)+C := by
  let q:=RobinGap.ratio (k+2) (3/40)
  have hq : 0≤q := by
    unfold q RobinGap.ratio
    have hs := Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
    have hsn := Real.sqrt_nonneg (2:ℝ)
    have hnum : 0≤8-4*(2-Real.sqrt 2)*(3/40) := by nlinarith
    exact add_nonneg (div_nonneg hnum (by norm_num)) (by norm_num)
  let C:=thinTrialAxialEnergy k D hD+2*β*q/(5*D)^2
  have hC : 0≤C:=add_nonneg (thin_trial_axial_energy_nonneg k hD) (div_nonneg (by positivity) (sq_nonneg _))
  refine ⟨C,hC,?_⟩
  intro ε b hε hε1 hb hbβ
  let K:=thinPhysicalCentered k D ε hD hε
  let g:ℝ→ℝ:=thinTrialBump D hD
  let f:=fun z : Point (k+3)=>g (z 0)
  have hg : ContDiff ℝ 1 g:=(thin_trial_bump_diff D hD).of_le (by simp)
  have hf : ContDiff ℝ 1 f:=hg.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).contDiff
  let u:=H1SmoothValue K.region f hf
  have H:=thin_trial_mass_grad k hD hε
  change 0<‖H1Mass K.region u‖^2 ∧
    (∑ i : Fin (k+3),‖partialMap K.region.carrier i u.val‖^2)=thinTrialAxialEnergy k D hD*‖H1Mass K.region u‖^2 at H
  have hS:=thin_trial_surface_upper k hD hε
  have hS' : ‖H1Trace K u‖^2≤thinSlopeConstant D ε*(q/ε)*‖H1Mass K.region u‖^2 := by
    rw [smooth_H1_mass_norm_sq K.region hf,smooth_H1_trace_norm_sq K hf]
    exact hS
  have hQ : robinActualQ K b u≤(thinTrialAxialEnergy k D hD+b*thinSlopeConstant D ε*(q/ε))*‖H1Mass K.region u‖^2 := by
    unfold robinActualQ
    rw [H.2]
    have H' := mul_le_mul_of_nonneg_left hS' hb
    nlinarith only [H']
  have hcoef : thinTrialAxialEnergy k D hD+b*thinSlopeConstant D ε*(q/ε)≤b/ε*q+C := by
    unfold C thinSlopeConstant
    have he : b*(1+(ε/(5*D))^2)*(q/ε)=b/ε*q+(b*ε*q)/(5*D)^2 := by
      field_simp <;> ring
    rw [he]
    have H1 : b*ε≤2*β := (mul_le_of_le_one_right hb hε1).trans hbβ
    have H2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right H1 hq) (sq_nonneg (5*D))
    linarith
  have H' := robin_first_rayleigh_lower K hb u
  exact le_of_mul_le_mul_right (H'.trans (hQ.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)))) H.1
#print axioms thin_ground_trial_upper
end RobinFull
