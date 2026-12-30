import ASEP1DLabSymmetricPhysicalMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem orderSupport_to_labSupport (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F):labPhysicalSupport R F:=by
  intro η ξ h
  apply hF
  intro x hx
  unfold palmOccupation
  split_ifs with hz
  · rfl
  · apply h
    unfold squeeze
    rw [abs_le] at hx ⊢
    split_ifs <;> omega
theorem labSupport_to_orderSupport (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F):orderPhysicalSupport (R+1) F:=by
  intro η ξ h
  apply hF
  intro x hx
  have H:=h (unsqueeze x) (by unfold unsqueeze;rw [abs_le] at hx ⊢;split_ifs <;> omega)
  simpa [palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze] using H
theorem labSupport_mono (R T:ℤ) (hRT:R≤T) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F):labPhysicalSupport T F:=by
  intro η ξ h
  exact hF _ _ fun x hx=>h x (hx.trans hRT)
theorem labGenerator_equalRadius (S:Finset ℤ) (p:ℤ→ℝ) (L R T:ℤ) (hR:0≤R) (hT:0≤T)
    (hZ:∀z∈S,|z|≤L) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hF':labPhysicalSupport T F):
    labEnvGenerator S p R L F=labEnvGenerator S p T L F:=by
  ext η
  exact (labEnvGenerator_cutoff S p R L (max (R+L) (T+L)) hR hZ (le_max_left _ _) F hF η).trans
    (labEnvGenerator_cutoff S p T L _ hT hZ (le_max_right _ _) F hF' η).symm
theorem labGenerator_add (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F G:(ℤ→Bool)→ℝ):
    labEnvGenerator S p R L (F+G)=labEnvGenerator S p R L F+labEnvGenerator S p R L G:=by
  ext η
  simp only [labEnvGenerator,Pi.add_apply]
  simp_rw [show ∀a b c d:ℝ,a+b-(c+d)=(a-c)+(b-d) by intros;ring,Finset.sum_add_distrib,mul_add]
  rw [Finset.sum_add_distrib]
theorem labGenerator_smul (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (a:ℝ) (F:(ℤ→Bool)→ℝ):
    labEnvGenerator S p R L (a•F)=a•labEnvGenerator S p R L F:=by
  ext η
  simp only [labEnvGenerator,Pi.smul_apply,smul_eq_mul]
  simp_rw [←mul_sub,←Finset.mul_sum,←mul_assoc,mul_comm (p _) a,mul_assoc]
  rw [←Finset.mul_sum]
theorem labGenerator_mem (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L R:ℤ) (hL:0≤L) (hR:0≤R) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:labPhysicalSupport R F.1):
    labEnvGenerator S p R L F.1∈LineCylinderSpace:=by
  obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
  exact ⟨labEnvGenerator_measurable S p R L _ hM,⟨_,labEnvGenerator_bound S p hp R L hR hL _ C hC⟩,R+2*L+1,by omega,labSupport_to_orderSupport _ _ (labEnvGenerator_support S p R L hL hZ _ hF)⟩
def labGeneratorLinear (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L):
    LineCylinderSpace→ₗ[ℝ]LineCylinderSpace where
  toFun F:=⟨labEnvGenerator S p (physicalCylinderRadius F) L F.1,
    labGenerator_mem S p hp L _ hL (physicalCylinderRadius_spec F).1 hZ F (orderSupport_to_labSupport _ _ (physicalCylinderRadius_spec F).2)⟩
  map_add' F G:=by
    apply Subtype.ext
    let R:=max (physicalCylinderRadius F) (physicalCylinderRadius G)
    have hR:0≤R:=(physicalCylinderRadius_spec F).1.trans (le_max_left _ _)
    have hF:=labSupport_mono _ R (le_max_left _ _) _ (orderSupport_to_labSupport _ _ (physicalCylinderRadius_spec F).2)
    have hG:=labSupport_mono _ R (le_max_right _ _) _ (orderSupport_to_labSupport _ _ (physicalCylinderRadius_spec G).2)
    have hFG:labPhysicalSupport R (F+G).1:=by intro η ξ h;change F.1 η+G.1 η=F.1 ξ+G.1 ξ;rw [hF _ _ h,hG _ _ h]
    change labEnvGenerator S p (physicalCylinderRadius (F+G)) L (F+G).1=labEnvGenerator S p (physicalCylinderRadius F) L F.1+labEnvGenerator S p (physicalCylinderRadius G) L G.1
    rw [labGenerator_equalRadius S p L _ R (physicalCylinderRadius_spec (F+G)).1 hR hZ _ (orderSupport_to_labSupport _ _ (physicalCylinderRadius_spec (F+G)).2) hFG,
      labGenerator_equalRadius S p L _ R (physicalCylinderRadius_spec F).1 hR hZ _ (orderSupport_to_labSupport _ _ (physicalCylinderRadius_spec F).2) hF,
      labGenerator_equalRadius S p L _ R (physicalCylinderRadius_spec G).1 hR hZ _ (orderSupport_to_labSupport _ _ (physicalCylinderRadius_spec G).2) hG]
    exact labGenerator_add S p R L F.1 G.1
  map_smul' a F:=by
    apply Subtype.ext
    let R:=physicalCylinderRadius F
    have hR:0≤R:=(physicalCylinderRadius_spec F).1
    have hF:labPhysicalSupport R (a•F).1:=by intro η ξ h;change a*F.1 η=a*F.1 ξ;rw [orderSupport_to_labSupport _ _ (physicalCylinderRadius_spec F).2 _ _ h]
    change labEnvGenerator S p (physicalCylinderRadius (a•F)) L (a•F).1=a•labEnvGenerator S p R L F.1
    rw [labGenerator_equalRadius S p L _ R (physicalCylinderRadius_spec (a•F)).1 hR hZ _ (orderSupport_to_labSupport _ _ (physicalCylinderRadius_spec (a•F)).2) hF]
    exact labGenerator_smul S p R L a F.1
theorem labGeneratorLinear_evalRadius (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L R:ℤ) (hL:0≤L) (hR:0≤R) (hZ:∀z∈S,|z|≤L)
    (F:LineCylinderSpace) (hF:labPhysicalSupport R F.1):
    (labGeneratorLinear S p hp L hL hZ F).1=labEnvGenerator S p R L F.1:=
  labGenerator_equalRadius S p L _ R (physicalCylinderRadius_spec F).1 hR hZ F.1 (orderSupport_to_labSupport _ _ (physicalCylinderRadius_spec F).2) hF
#print axioms orderSupport_to_labSupport
#print axioms labSupport_to_orderSupport
#print axioms labSupport_mono
#print axioms labGenerator_equalRadius
#print axioms labGenerator_add
#print axioms labGenerator_smul
#print axioms labGenerator_mem
#print axioms labGeneratorLinear
#print axioms labGeneratorLinear_evalRadius
end
end ASEP1D
