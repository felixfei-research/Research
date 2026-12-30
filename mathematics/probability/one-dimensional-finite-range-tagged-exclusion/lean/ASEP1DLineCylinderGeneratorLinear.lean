import ASEP1DLineCylinderSpace
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def physicalCylinderRadius (F:LineCylinderSpace):ℤ:=F.property.2.2.choose
theorem physicalCylinderRadius_spec (F:LineCylinderSpace):0≤physicalCylinderRadius F∧orderPhysicalSupport (physicalCylinderRadius F) F.1:=F.property.2.2.choose_spec
def lineGeneratorRaw (m:Bool) (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ):((ℤ→Bool)→ℝ):=
  if m then markedEnvGenerator S p R L F else orderEnvGenerator S p R L F
theorem lineGeneratorRaw_equalRadius (m:Bool) (S:Finset ℤ) (p:ℤ→ℝ) (L R T:ℤ) (hR:0≤R) (hT:0≤T)
    (hZ:∀z∈S,|z|≤L) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (hF':orderPhysicalSupport T F):
    lineGeneratorRaw m S p R L F=lineGeneratorRaw m S p T L F:=by
  ext η
  cases m
  · exact (orderEnvGenerator_cutoff S p R L (max (R+L) (T+L)) hR hZ (le_max_left _ _) F hF η).trans
      (orderEnvGenerator_cutoff S p T L _ hT hZ (le_max_right _ _) F hF' η).symm
  · exact (markedEnvGenerator_cutoff S p R L (max (R+L) (T+L)) hR hZ (le_max_left _ _) F hF η).trans
      (markedEnvGenerator_cutoff S p T L _ hT hZ (le_max_right _ _) F hF' η).symm
theorem lineGeneratorRaw_add (m:Bool) (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F G:(ℤ→Bool)→ℝ):
    lineGeneratorRaw m S p R L (F+G)=lineGeneratorRaw m S p R L F+lineGeneratorRaw m S p R L G:=by
  ext η
  cases m <;> simp only [lineGeneratorRaw,Bool.false_eq_true,if_false,if_true,markedEnvGenerator,orderEnvGenerator,Pi.add_apply]
  all_goals simp_rw [show ∀a b c d:ℝ,a+b-(c+d)=(a-c)+(b-d) by intros;ring,Finset.sum_add_distrib,mul_add];rw [Finset.sum_add_distrib]
theorem lineGeneratorRaw_smul (m:Bool) (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (a:ℝ) (F:(ℤ→Bool)→ℝ):
    lineGeneratorRaw m S p R L (a•F)=a•lineGeneratorRaw m S p R L F:=by
  ext η
  cases m <;> simp only [lineGeneratorRaw,Bool.false_eq_true,if_false,if_true,markedEnvGenerator,orderEnvGenerator,Pi.smul_apply,smul_eq_mul]
  all_goals simp_rw [←mul_sub,←Finset.mul_sum,←mul_assoc,mul_comm (p _) a,mul_assoc];rw [←Finset.mul_sum]
theorem lineGeneratorRaw_mem (m:Bool) (S:Finset ℤ) (hS0:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L R:ℤ) (hL:0≤L) (hR:0≤R) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):
    lineGeneratorRaw m S p R L F.1∈LineCylinderSpace:=by
  obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
  cases m
  · exact ⟨orderEnvGenerator_measurable S p R L _ hM,⟨_,orderEnvGenerator_bound S p hp R L hR hL _ C hC⟩,R+2*L,by omega,orderEnvGenerator_support S p R L hL hZ _ hF⟩
  · exact ⟨markedEnvGenerator_measurable S p R L _ hM,⟨_,markedEnvGenerator_bound S p hp R L hR hL _ C hC⟩,R+2*L,by omega,markedEnvGenerator_support S p hS0 R L hL hZ _ hF⟩
def lineGeneratorLinear (m:Bool) (S:Finset ℤ) (hS0:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L):
    LineCylinderSpace→ₗ[ℝ]LineCylinderSpace where
  toFun F:=⟨lineGeneratorRaw m S p (physicalCylinderRadius F) L F.1,
    lineGeneratorRaw_mem m S hS0 p hp L _ hL (physicalCylinderRadius_spec F).1 hZ F (physicalCylinderRadius_spec F).2⟩
  map_add' F G:=by
    apply Subtype.ext
    let R:=max (physicalCylinderRadius F) (physicalCylinderRadius G)
    have hR:0≤R:=(physicalCylinderRadius_spec F).1.trans (le_max_left _ _)
    have hF:=physicalSupport_mono _ R (le_max_left _ _) _ (physicalCylinderRadius_spec F).2
    have hG:=physicalSupport_mono _ R (le_max_right _ _) _ (physicalCylinderRadius_spec G).2
    have hFG:orderPhysicalSupport R (F+G).1:=by intro η ξ h;change F.1 η+G.1 η=F.1 ξ+G.1 ξ;rw [hF _ _ h,hG _ _ h]
    change lineGeneratorRaw m S p (physicalCylinderRadius (F+G)) L (F+G).1=lineGeneratorRaw m S p (physicalCylinderRadius F) L F.1+lineGeneratorRaw m S p (physicalCylinderRadius G) L G.1
    rw [lineGeneratorRaw_equalRadius m S p L _ R (physicalCylinderRadius_spec (F+G)).1 hR hZ _ (physicalCylinderRadius_spec (F+G)).2 hFG,
      lineGeneratorRaw_equalRadius m S p L _ R (physicalCylinderRadius_spec F).1 hR hZ _ (physicalCylinderRadius_spec F).2 hF,
      lineGeneratorRaw_equalRadius m S p L _ R (physicalCylinderRadius_spec G).1 hR hZ _ (physicalCylinderRadius_spec G).2 hG]
    exact lineGeneratorRaw_add m S p R L F.1 G.1
  map_smul' a F:=by
    apply Subtype.ext
    let R:=physicalCylinderRadius F
    have hR:0≤R:=(physicalCylinderRadius_spec F).1
    have hF:orderPhysicalSupport R (a•F).1:=by intro η ξ h;change a*F.1 η=a*F.1 ξ;rw [(physicalCylinderRadius_spec F).2 _ _ h]
    change lineGeneratorRaw m S p (physicalCylinderRadius (a•F)) L (a•F).1=a•lineGeneratorRaw m S p R L F.1
    rw [lineGeneratorRaw_equalRadius m S p L _ R (physicalCylinderRadius_spec (a•F)).1 hR hZ _ (physicalCylinderRadius_spec (a•F)).2 hF]
    exact lineGeneratorRaw_smul m S p R L a F.1
#print axioms physicalCylinderRadius_spec
#print axioms lineGeneratorRaw_equalRadius
#print axioms lineGeneratorRaw_add
#print axioms lineGeneratorRaw_smul
#print axioms lineGeneratorRaw_mem
#print axioms lineGeneratorLinear
end
end ASEP1D
