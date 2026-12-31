import BaurActualRadialCoordinates

/-! Actual closed radial interval coordinates and the magnetic
quotient prior to the angular min–max step. -/
set_option maxHeartbeats 5000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
namespace BaurAnnulus

theorem actual_radius_monotone (B:ℝ) (hB:0<B) : Monotone (actualRadius B):=by
  intro x y hxy
  unfold actualRadius
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (by norm_num)) hB.le

theorem actual_X_monotone (B:ℝ) (hB:0<B):MonotoneOn (actualX B) (Ici 0):=by
  intro x hx y hy hxy
  unfold actualX
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) hB.le) (by norm_num)

theorem actual_X_radial_image (B l u:ℝ) (hB:0<B) (hl:0<l) (hlu:l≤u):
    actualX B '' uIcc (actualRadius B l) (actualRadius B u) ⊆ Icc l u:=by
  have hle:=actual_radius_monotone B hB hlu
  rw [uIcc_of_le hle]
  rintro x ⟨r,hr,rfl⟩
  have hR:0<actualRadius B l:=actual_radius_positive B l hB hl
  have hR':0<actualRadius B u:=actual_radius_positive B u hB (hl.trans_le hlu)
  have hm:=actual_X_monotone B hB
  constructor
  · have h:=hm (show actualRadius B l∈Ici 0 from hR.le)
      (show r∈Ici 0 from hR.le.trans hr.1) hr.1
    rwa [actual_X_radius B l hB hl.le] at h
  · have h:=hm (show r∈Ici 0 from hR.le.trans hr.1)
      (show actualRadius B u∈Ici 0 from hR'.le) hr.2
    rwa [actual_X_radius B u hB (hl.le.trans hlu)] at h

theorem actual_X_energy_continuousOn (B:ℝ) (m:ℕ) (v dv:ℝ→ℝ) (l u:ℝ)
    (hl:0<l) (hvc:ContinuousOn v (Icc l u)) (hdc:ContinuousOn dv (Icc l u)):
    ContinuousOn (actualMagneticXEnergy B m v dv) (Icc l u):=by
  unfold actualMagneticXEnergy
  have hn:∀ x∈Icc l u, (2:ℝ)*x≠0:=fun x hx=>(mul_pos (by norm_num) (hl.trans_le hx.1)).ne'
  have hA:ContinuousOn (fun x:ℝ=>((m:ℝ)-x)/(2*x)) (Icc l u):=
    (continuousOn_const.sub continuousOn_id).div (continuousOn_const.mul continuousOn_id) hn
  have hB:ContinuousOn (fun x:ℝ=>((m:ℝ)-x)^2/(2*x)) (Icc l u):=
    ((continuousOn_const.sub continuousOn_id).pow 2).div (continuousOn_const.mul continuousOn_id) hn
  exact (continuousOn_const.mul (w_continuous m).continuousOn).mul
    (((continuousOn_const.mul continuousOn_id).mul ((hdc.add (hA.mul hvc)).pow 2)).add (hB.mul (hvc.pow 2)))

theorem actual_radial_interval_norm_energy (B:ℝ) (m:ℕ) (hB:0<B) (v dv:ℝ→ℝ) (l u:ℝ)
    (hl:0<l) (hlu:l≤u)
    (hd:∀ x∈Icc l u,HasDerivAt v (dv x) x)
    (hvc:ContinuousOn v (Icc l u)) (hdc:ContinuousOn dv (Icc l u)):
    (∫ r in actualRadius B l..actualRadius B u,(actualRadialTrial B m v r)^2*r)=
      ((2/B)^m/B)*(∫ x in l..u,w m x*(v x)^2) ∧
    (∫ r in actualRadius B l..actualRadius B u,actualRadialEnergy B m v dv r*r)=
      ((2/B)^m/B)*(B*(∫ x in l..u,w m x*(v x)^2)+2*B*(∫ x in l..u,p m x*(dv x)^2)+
        B*(actualGroundBoundary m v u-actualGroundBoundary m v l)):=by
  have hinc:=actual_X_radial_image B l u hB hl hlu
  have hN:ContinuousOn (fun x=>w m x*(v x)^2) (Icc l u):=(w_continuous m).continuousOn.mul (hvc.pow 2)
  have hQ:ContinuousOn (fun x=>p m x*(dv x)^2) (Icc l u):=(p_continuous m).continuousOn.mul (hdc.pow 2)
  have hE:=actual_X_energy_continuousOn B m v dv l u hl hvc hdc
  have hnorm:=actual_radial_norm_integral B m hB v (actualRadius B l) (actualRadius B u) (hN.mono hinc)
  have henergy:=actual_radial_energy_integral B m hB v dv (actualRadius B l) (actualRadius B u)
    (actual_radius_positive B l hB hl) (actual_radius_monotone B hB hlu) (hE.mono hinc)
  rw [actual_X_radius B l hB hl.le,actual_X_radius B u hB (hl.le.trans hlu)] at hnorm henergy
  have hibp:=actual_radial_ground_transform_interval B m v dv l u hl hlu
    (fun x hx=>hd x (by rwa [uIcc_of_le hlu] at hx))
    ((by rwa [uIcc_of_le hlu] : ContinuousOn (actualMagneticXEnergy B m v dv) (uIcc l u)).intervalIntegrable)
    ((by rwa [uIcc_of_le hlu] : ContinuousOn (fun x=>w m x*(v x)^2) (uIcc l u)).intervalIntegrable)
    ((by rwa [uIcc_of_le hlu] : ContinuousOn (fun x=>p m x*(dv x)^2) (uIcc l u)).intervalIntegrable)
  rw [hibp] at henergy
  exact ⟨hnorm,henergy⟩

#print axioms BaurAnnulus.actual_radius_monotone
#print axioms BaurAnnulus.actual_X_monotone
#print axioms BaurAnnulus.actual_X_radial_image
#print axioms BaurAnnulus.actual_X_energy_continuousOn
#print axioms BaurAnnulus.actual_radial_interval_norm_energy
end BaurAnnulus
