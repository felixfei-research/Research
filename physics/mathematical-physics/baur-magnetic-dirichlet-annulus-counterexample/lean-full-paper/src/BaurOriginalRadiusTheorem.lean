import BaurOriginalScaledTheorem
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 2400000

def baurUnitDiskRadius:ℝ:=1/Real.sqrt Real.pi
def baurOriginalDisk:Set ℂ:=ball 0 baurUnitDiskRadius
def baurOriginalAnnulus (ε:ℝ):Set ℂ:=actualAnnulus ε (Real.sqrt (baurUnitDiskRadius^2+ε^2))

theorem baur_unit_disk_radius_pos:0<baurUnitDiskRadius:=by unfold baurUnitDiskRadius;positivity

theorem baur_unit_disk_radius_sq:baurUnitDiskRadius^2=1/Real.pi := by
  unfold baurUnitDiskRadius
  rw [div_pow,one_pow,Real.sq_sqrt Real.pi_pos.le]

theorem baur_unit_disk_scaled_radius (B:ℝ) (hB:0<B):
    actualRadius B (B/(2*Real.pi))=baurUnitDiskRadius := by
  unfold actualRadius
  rw [show 2*(B/(2*Real.pi))/B=1/Real.pi by field_simp]
  rw [←baur_unit_disk_radius_sq,Real.sqrt_sq baur_unit_disk_radius_pos.le]

theorem baur_original_disk_scaled (B:ℝ) (hB:0<B):
    actualGeneralDiskDomain B (B/(2*Real.pi))=baurOriginalDisk := by
  unfold actualGeneralDiskDomain baurOriginalDisk
  rw [baur_unit_disk_scaled_radius B hB]

theorem baur_original_annulus_scaled (B:ℝ) (hB:0<B) {ε:ℝ} (hε:0≤ε):
    actualAnnulus (actualRadius B (actualX B ε)) (actualRadius B (B/(2*Real.pi)+actualX B ε))=
      baurOriginalAnnulus ε := by
  rw [baur_radius_X B hB hε]
  unfold baurOriginalAnnulus actualRadius actualX
  rw [baur_unit_disk_radius_sq]
  congr 2
  field_simp

theorem baur_physical_eigenvalue_congr (B:ℝ) {Ω Ω':Set ℂ} (h:Ω=Ω') (hΩ:IsOpen Ω) (hΩ':IsOpen Ω') (n:ℕ):
    baurPhysicalEigenvalue B hΩ n=baurPhysicalEigenvalue B hΩ' n := by subst Ω';rfl

theorem baur_original_small_hole (n:ℕ) (hn:3≤n) (B:ℝ) (hB:2*Real.pi*(n:ℝ)≤B):
    ∃ ε0:ℝ,0<ε0 ∧ ∀ ε:ℝ,0<ε→ε<ε0→
      (volume:Measure ℂ).real (baurOriginalAnnulus ε)=1 ∧
      (volume:Measure ℂ).real baurOriginalDisk=1 ∧
      baurPhysicalEigenvalue B (Ω:=baurOriginalAnnulus ε) (isOpen_Ioo.preimage continuous_norm) n <
        baurPhysicalEigenvalue B (Ω:=baurOriginalDisk) isOpen_ball n := by
  cases n with
  | zero=>omega
  | succ k=>
    have hB0:0<B:=(show 0<2*Real.pi*((k+1:ℕ):ℝ) by positivity).trans_le hB
    have hFlux:((k+1:ℕ):ℝ)≤B/(2*Real.pi):=(le_div_iff₀ (by positivity)).mpr (by linarith)
    have H:=baur_scaled_counterexample_all k hn B hB0 hFlux
    obtain ⟨δ,hδ,hsmall⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp H
    have hδp:0<δ:=hδ
    let ε0:=actualRadius B δ
    refine ⟨ε0,actual_radius_positive B δ hB0 hδp,?_⟩
    intro ε hε hε0
    have hαp:0<actualX B ε:=by unfold actualX;positivity
    have hαlt:actualX B ε<δ:=by
      have hh:actualX B ε<actualX B ε0:=(actual_X_strictMonoOn B hB0) hε.le
        (actual_radius_positive B δ hB0 hδp).le hε0
      rwa [show actualX B ε0=δ from actual_X_radius B δ hB0 hδp.le] at hh
    have T:=hsmall ⟨hαp,hαlt⟩
    have ha:=T.2.1
    have hp:=T.2.2
    have hD:=actual_general_disk_unit_area B hB0
    rw [baur_original_annulus_scaled B hB0 hε.le] at ha
    rw [baur_original_disk_scaled B hB0] at hD
    rw [baur_physical_eigenvalue_congr B (baur_original_annulus_scaled B hB0 hε.le) _ (isOpen_Ioo.preimage continuous_norm) _,
      baur_physical_eigenvalue_congr B (baur_original_disk_scaled B hB0) _ isOpen_ball _] at hp
    exact ⟨ha,hD,hp⟩

theorem baur_original_explicit_hole:
    ∃ ε:ℝ,0<ε ∧ (6*Real.pi)*ε^2/2=(2:ℝ)^(-128:ℤ) ∧
      (volume:Measure ℂ).real (baurOriginalAnnulus ε)=1 ∧
      (volume:Measure ℂ).real baurOriginalDisk=1 ∧
      baurPhysicalEigenvalue (6*Real.pi) (Ω:=baurOriginalAnnulus ε) (isOpen_Ioo.preimage continuous_norm) 3<
      baurPhysicalEigenvalue (6*Real.pi) (Ω:=baurOriginalDisk) isOpen_ball 3 := by
  let B:=6*Real.pi
  have hB:0<B:=by dsimp [B];positivity
  have hβ:B/(2*Real.pi)=3:=by dsimp [B];field_simp <;> norm_num
  let ε:=actualRadius B a
  have hε:0<ε:=actual_radius_positive B a hB a_pos
  have hX:actualX B ε=a:=actual_X_radius B a hB a_pos.le
  have hA:actualExplicitAnnulus B=baurOriginalAnnulus ε:=by
    rw [←baur_original_annulus_scaled B hB hε.le,hX,hβ]
    rfl
  have hD:actualGeneralDiskDomain B 3=baurOriginalDisk:=by
    rw [←hβ,baur_original_disk_scaled B hB]
  have hArea:=actual_general_annular_unit_area B hB a a_pos.le
  rw [hβ] at hArea
  change (volume:Measure ℂ).real (actualExplicitAnnulus B)=1 at hArea
  rw [hA] at hArea
  have hDarea:=actual_general_disk_unit_area B hB
  rw [baur_original_disk_scaled B hB] at hDarea
  have H:=baur_explicit_scaled_counterexample B hB
  rw [baur_physical_eigenvalue_congr B hA _ (isOpen_Ioo.preimage continuous_norm) _,
    baur_physical_eigenvalue_congr B hD _ isOpen_ball _] at H
  refine ⟨ε,hε,?_,hArea,hDarea,H⟩
  change actualX B ε=(2:ℝ)^(-128:ℤ)
  rw [hX]
  unfold a
  norm_num

#print axioms baur_original_small_hole
#print axioms baur_original_explicit_hole
end BaurAnnulus
