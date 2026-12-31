import BaurPhysicalEigenvalue
import BaurExplicitClosedTrial
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal InnerProductSpace
namespace BaurAnnulus
set_option maxHeartbeats 2400000

theorem baur_physical_disk_lower (B:ℝ) (hB:0<B) (k:ℕ) {β ν:ℝ}
    (hβ:0<β) (E:ActualPositiveRadialEigen k β ν) (hν:ν≤1) (hE:E.v=baurKummer k ν):
    B+2*B*ν≤baurPhysicalEigenvalue B (Ω:=actualGeneralDiskDomain B β) isOpen_ball (k+1) := by
  let Ω:=actualGeneralDiskDomain B β
  have hΩ:IsOpen Ω:=isOpen_ball
  have hR:0<actualRadius B β:=actual_radius_positive B β hB hβ
  have hne:Ω.Nonempty:=⟨0,by simp [Ω,actualGeneralDiskDomain,hR]⟩
  have hBound:∀ z∈Ω,‖z‖<actualRadius B β:=by intro z hz;simpa [Ω,actualGeneralDiskDomain,Metric.mem_ball,dist_zero_right] using hz
  obtain ⟨P⟩:=baur_physical_eigen_prefix B hΩ hne hR hBound (k+1)
  let J:=baurFormInclusion B hΩ.measurableSet
  let γ:=1/P.μ (Fin.last k)-1
  have hc:BaurEnergyCeiling (E:=baurFormSpace B Ω) (F:=baurPhysicalState Ω) J (k+1) γ:=
    baur_prefix_ceiling_attained (E:=baurFormSpace B Ω) (F:=baurPhysicalState Ω) P
  obtain ⟨Z,hZ,hCeil⟩:=hc
  obtain ⟨c,hcn,hI⟩:=baur_disk_closed_n_plane_obstruction B hB k hβ E hν hE
    (fun i=>baurFormClass (Z i)) (fun i=>baur_form_class_mem (Z i))
  let x:=∑ i,c i•Z i
  have hsum:baurFormClass x=∑ i,c i•baurFormClass (Z i):=baur_form_class_sum Z c
  rw [←hsum,(baur_form_mass_energy hΩ x).1,(baur_form_mass_energy hΩ x).2] at hI
  have hx:x≠0:=by
    intro hz
    have H:c=0:=funext (Fintype.linearIndependent_iff.mp hZ c hz)
    rw [H,norm_zero] at hcn
    norm_num at hcn
  have hJx:J x≠0:=by
    intro hz
    exact hx ((baur_form_inclusion_injective B hΩ.measurableSet) (hz.trans (map_zero J).symm))
  have hp:0<‖J x‖^2:=sq_pos_of_pos (norm_pos_iff.mpr hJx)
  have H:=hCeil c
  change ‖x‖^2-‖J x‖^2≤γ*‖J x‖^2 at H
  change (B+2*B*ν)*‖J x‖^2≤‖x‖^2-‖J x‖^2 at hI
  have h:= (mul_le_mul_right hp).mp (hI.trans H)
  change B+2*B*ν≤baurPhysicalEigenvalue B hΩ (k+1)
  rw [baur_physical_eigenvalue_eq B hΩ P]
  exact h

theorem baur_annulus_nonempty {l u:ℝ} (hl:0<l) (hlu:l<u):(actualAnnulus l u).Nonempty := by
  refine ⟨(((l+u)/2:ℝ):ℂ),?_⟩
  change l<‖(((l+u)/2:ℝ):ℂ)‖∧‖(((l+u)/2:ℝ):ℂ)‖<u
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  exact ⟨by linarith,by linarith⟩

theorem baur_physical_annulus_upper (B:ℝ) {l u:ℝ} (hl:0<l) (hlu:l<u) (k:ℕ) (γ:ℝ)
    (Z:Fin (k+1)→BaurPlaneAmbient) (hZ:∀ i,Z i∈baurMagH10 B (actualAnnulus l u))
    (hTrial:∀ c:Fin (k+1)→ℂ,c≠0→0<baurMagMass (∑ i,c i•Z i) ∧
      baurMagEnergy (∑ i,c i•Z i)<γ*baurMagMass (∑ i,c i•Z i)):
    baurPhysicalEigenvalue B (Ω:=actualAnnulus l u) (isOpen_Ioo.preimage continuous_norm) (k+1)<γ := by
  let Ω:=actualAnnulus l u
  have hΩ:IsOpen Ω:=isOpen_Ioo.preimage continuous_norm
  have hBound:∀ z∈Ω,‖z‖<u:=fun z hz=>hz.2
  obtain ⟨P⟩:=baur_physical_eigen_prefix B hΩ (baur_annulus_nonempty hl hlu) (hl.trans hlu) hBound (k+1)
  let V(i:Fin (k+1)):baurFormSpace B Ω:=baurPhysicalFormFromGraph B (Z i) (hZ i)
  obtain ⟨c,hc,hObs⟩:=baur_prefix_obstruction (E:=baurFormSpace B Ω) (F:=baurPhysicalState Ω) P V
  let x:=∑ i,c i•V i
  let J:=baurFormInclusion B hΩ.measurableSet
  have hsum:baurFormClass x=∑ i,c i•Z i:=by
    rw [baur_form_class_sum]
    simp_rw [V,baur_form_from_graph_class]
  have H:=hTrial c hc
  rw [←hsum,(baur_form_mass_energy hΩ x).1,(baur_form_mass_energy hΩ x).2] at H
  change ‖J x‖^2≤P.μ (Fin.last k)*‖x‖^2 at hObs
  change 0<‖J x‖^2 ∧ ‖x‖^2-‖J x‖^2<γ*‖J x‖^2 at H
  have hμ:=P.pos (Fin.last k)
  have hRate:1/P.μ (Fin.last k)-1<γ:=by
    have H1:‖J x‖^2/P.μ (Fin.last k)≤‖x‖^2:=(div_le_iff₀ hμ).mpr (by linarith)
    have H2:(1/P.μ (Fin.last k)-1)*‖J x‖^2<γ*‖J x‖^2:=by
      calc
        _=‖J x‖^2/P.μ (Fin.last k)-‖J x‖^2:=by ring
        _≤‖x‖^2-‖J x‖^2:=sub_le_sub_right H1 _
        _<_:=H.2
    exact (mul_lt_mul_right H.1).mp H2
  change baurPhysicalEigenvalue B hΩ (k+1)<γ
  rw [baur_physical_eigenvalue_eq B hΩ P]
  exact hRate

#print axioms baur_physical_disk_lower
#print axioms baur_physical_annulus_upper
end BaurAnnulus
