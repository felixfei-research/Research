import ASEP1DMarkedGeneratorSupport
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem physicalSupport_mono (R T:ℤ) (hRT:R≤T) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F):orderPhysicalSupport T F:=by
  intro η ξ h
  exact hF _ _ fun x hx=>h x (hx.trans hRT)
theorem markedEnvGenerator_cutoff (S:Finset ℤ) (p:ℤ→ℝ) (R L K:ℤ) (hR:0≤R) (hL:∀z∈S,|z|≤L) (hK:R+L≤K)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (η:ℤ→Bool):
    markedEnvGenerator S p R L F η=∑z∈S,p z*∑u∈Finset.Icc (-K) K,(F (markedArrowUpdate u z η)-F η):=by
  unfold markedEnvGenerator
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  apply Finset.sum_subset
  · intro x hx;rw [Finset.mem_Icc] at hx ⊢;omega
  · intro u hu hnot
    have H:R+L < |u|:=by rw [Finset.mem_Icc,←abs_le] at hnot;omega
    have hu0:u≠0:=by have hh:=abs_nonneg z;have hZ:=hL z hz;intro he;rw [he,abs_zero] at H;omega
    rw [markedArrowUpdate,if_neg hu0,bulkUpdate_farPhysical R F hF hR η u z (by linarith [hL z hz]),sub_self]
def LineCylinderSpace:Submodule ℝ ((ℤ→Bool)→ℝ) where
  carrier:={F|Measurable F∧(∃C:ℝ,∀η,|F η|≤C)∧∃R:ℤ,0≤R∧orderPhysicalSupport R F}
  zero_mem':=⟨measurable_const,⟨0,by simp⟩,0,le_rfl,by intro η ξ h;rfl⟩
  add_mem':=by
    intro F G hF hG
    obtain ⟨hFM,⟨A,hA⟩,R,hR,hRS⟩:=hF
    obtain ⟨hGM,⟨B,hB⟩,T,hT,hTS⟩:=hG
    refine ⟨hFM.add hGM,⟨A+B,fun η=>(abs_add_le _ _).trans (add_le_add (hA η) (hB η))⟩,max R T,hR.trans (le_max_left _ _),?_⟩
    intro η ξ h
    change F η+G η=F ξ+G ξ
    rw [hRS _ _ (fun x hx=>h x (hx.trans (le_max_left _ _))),hTS _ _ (fun x hx=>h x (hx.trans (le_max_right _ _)))]
  smul_mem':=by
    intro a F hF
    obtain ⟨hFM,⟨A,hA⟩,R,hR,hRS⟩:=hF
    refine ⟨hFM.const_mul a,⟨|a| * A,?_⟩,R,hR,?_⟩
    · intro η
      change |a*F η|≤_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hA η) (abs_nonneg _)
    · intro η ξ h
      change a*F η=a*F ξ
      rw [hRS η ξ h]
theorem lineCylinder_memLp (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace):
    MemLp (F:((ℤ→Bool)→ℝ)) 2 (palmMeasure ρ hρ hρ1):=by
  obtain ⟨hM,⟨C,hC⟩,hR⟩:=F.2
  exact MemLp.of_bound hM.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun η=>by rw [Real.norm_eq_abs];exact hC η)
def lineCylinderToLp (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):LineCylinderSpace→ₗ[ℝ]LineL2 ρ hρ hρ1 where
  toFun F:=MemLp.toLp _ (lineCylinder_memLp ρ hρ hρ1 F)
  map_add' F G:=by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 (F+G)),MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 F),MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 G),Lp.coeFn_add (MemLp.toLp _ (lineCylinder_memLp ρ hρ hρ1 F)) (MemLp.toLp _ (lineCylinder_memLp ρ hρ hρ1 G))] with η h1 h2 h3 h4
    rw [h1,h4]
    change F.1 η+G.1 η=(MemLp.toLp _ (lineCylinder_memLp ρ hρ hρ1 F)) η+(MemLp.toLp _ (lineCylinder_memLp ρ hρ hρ1 G)) η
    rw [h2,h3]
  map_smul' a F:=by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 (a•F)),MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 F),Lp.coeFn_smul a (MemLp.toLp _ (lineCylinder_memLp ρ hρ hρ1 F))] with η h1 h2 h3
    rw [h1,RingHom.id_apply,h3]
    change a*F.1 η=a*_
    rw [h2]
#print axioms physicalSupport_mono
#print axioms markedEnvGenerator_cutoff
#print axioms lineCylinder_memLp
#print axioms lineCylinderToLp
end
end ASEP1D
