import BaurDiskComplexSectorLower
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology ENNReal
namespace BaurAnnulus
set_option maxHeartbeats 1800000

theorem baur_disk_punctured_integral_lower (B:ℝ) (hB:0<B) (k:ℕ) {β ν:ℝ}
    (E:ActualPositiveRadialEigen k β ν) (hν:ν≤1) (hE:E.v=baurKummer k ν)
    {a b:ℝ} (ha:0<a) (hab:a≤b) (hb:b<β) {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f)
    (hL:∀ z:ℂ,‖z‖≤actualRadius B a→f z=0) (hR:∀ z:ℂ,actualRadius B b≤‖z‖→f z=0)
    (hNode:∀ m:Fin k,baurModeCoeff f (m.val:ℤ) (actualRadius B (actualDiskNode m.val))=0):
    (B+2*B*ν)*(∫ z in actualAnnulus (actualRadius B a) (actualRadius B b),‖f z‖^2)≤
      ∫ z in actualAnnulus (actualRadius B a) (actualRadius B b),actualMagneticEnergyDensity B f z := by
  have hl:0<actualRadius B a:=actual_radius_positive B a hB ha
  have hlu:=actual_radius_monotone B hB hab
  have hMass:=baur_disk_mass_decomposition hf _ _ hl.le hlu
  have hEnergy:=baur_disk_energy_decomposition hf B _ _ hl.le hlu
  have H(m:ℤ):(B+2*B*ν)*baurSectorMass f (actualRadius B a) (actualRadius B b) m≤
      baurSectorEnergy B f (actualRadius B a) (actualRadius B b) m := by
    apply baur_complex_disk_sector_lower B hB k E hν hE ha hab hb m hf hL hR
    intro hm hk
    have he:(m.toNat:ℤ)=m := Int.toNat_of_nonneg hm
    simpa only [he] using hNode ⟨m.toNat,hk⟩
  have hsum:=Summable.tsum_le_tsum H (hMass.1.mul_left _) hEnergy.1
  rw [tsum_mul_left] at hsum
  rw [hMass.2,hEnergy.2]
  have H2:=mul_le_mul_of_nonneg_left hsum (show 0≤2*Real.pi by positivity)
  linarith

theorem baur_disk_punctured_state_global {f:ℂ→ℂ} {l u:ℝ}
    (hL:∀ z:ℂ,‖z‖≤l→f z=0) (hR:∀ z:ℂ,u≤‖z‖→f z=0):
    (∫ z,‖f z‖^2)=∫ z in actualAnnulus l u,‖f z‖^2 := by
  rw [←MeasureTheory.integral_indicator (actual_annulus_measurable l u)]
  apply congrArg (fun g:ℂ→ℝ=>∫ z,g z)
  funext z
  by_cases hz:z∈actualAnnulus l u
  · rw [Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem hz]
    have H:¬(l<‖z‖∧‖z‖<u):=hz
    rcases not_and_or.mp H with H|H
    · simp [hL z (le_of_not_gt H)]
    · simp [hR z (le_of_not_gt H)]

theorem baur_disk_punctured_energy_global (B:ℝ) {f:ℂ→ℂ} {l u:ℝ}
    (hL:∀ z:ℂ,‖z‖≤l→f z=0) (hR:∀ z:ℂ,u≤‖z‖→f z=0):
    (∫ z,actualMagneticEnergyDensity B f z)=∫ z in actualAnnulus l u,actualMagneticEnergyDensity B f z := by
  rw [←MeasureTheory.integral_indicator (actual_annulus_measurable l u)]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [actual_plane_norm_seam_null l,actual_plane_norm_seam_null u] with z hzl hzu
  by_cases hz:z∈actualAnnulus l u
  · rw [Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem hz]
    have H:¬(l<‖z‖∧‖z‖<u):=hz
    rcases not_and_or.mp H with H|H
    · have hlt:‖z‖<l:=lt_of_le_of_ne (le_of_not_gt H) hzl
      have h0:f z=0:=hL z hlt.le
      have he:f=ᶠ[𝓝 z] (0:ℂ→ℂ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with w hw
        exact hL w hw.le
      have hd:fderiv ℝ f z=0:=by simpa using he.fderiv_eq
      simp [actualMagneticEnergyDensity,actualMagneticDirectional,h0,hd]
    · have hlt:u<‖z‖:=lt_of_le_of_ne (le_of_not_gt H) hzu.symm
      have h0:f z=0:=hR z hlt.le
      have he:f=ᶠ[𝓝 z] (0:ℂ→ℂ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with w hw
        exact hR w hw.le
      have hd:fderiv ℝ f z=0:=by simpa using he.fderiv_eq
      simp [actualMagneticEnergyDensity,actualMagneticDirectional,h0,hd]

theorem baur_disk_graph_punctured_lower (B:ℝ) (hB:0<B) (k:ℕ) {β ν:ℝ}
    (E:ActualPositiveRadialEigen k β ν) (hν:ν≤1) (hE:E.v=baurKummer k ν)
    {a b:ℝ} (ha:0<a) (hab:a≤b) (hb:b<β) {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (hc:HasCompactSupport f)
    (hL:∀ z:ℂ,‖z‖≤actualRadius B a→f z=0) (hR:∀ z:ℂ,actualRadius B b≤‖z‖→f z=0)
    (hNode:∀ m:Fin k,baurModeCoeff f (m.val:ℤ) (actualRadius B (actualDiskNode m.val))=0):
    (B+2*B*ν)*baurMagMass (baurMagGraph B f)≤baurMagEnergy (baurMagGraph B f) := by
  have H:=baur_disk_punctured_integral_lower B hB k E hν hE ha hab hb hf hL hR hNode
  rw [baur_mag_graph_energy hf hc B,baur_disk_punctured_energy_global B hL hR]
  unfold baurMagMass baurMagGraph
  rw [baur_plane_ToLp_square (hf.continuous.memLp_of_hasCompactSupport hc),baur_disk_punctured_state_global hL hR]
  exact H

#print axioms baur_disk_punctured_integral_lower
#print axioms baur_disk_punctured_energy_global
#print axioms baur_disk_graph_punctured_lower
end BaurAnnulus
