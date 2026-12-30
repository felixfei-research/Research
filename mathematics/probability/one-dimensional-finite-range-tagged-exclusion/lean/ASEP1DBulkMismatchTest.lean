import ASEP1DBulkJumpCandidates
import ASEPFiniteRangeMarkedFiniteSupportTaylor
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
def bulkMismatch (D:Finset Site) (x:Site) (V:Finset Site) (u:ASEPFiniteRangeMarkedState D):Set (ASEPFiniteRangeMarkedState D):=
  {v|v.2=u.2 ∧ v.1 x≠u.1 x ∧ ∀b∈bulkCandidates D x,∃y∈V,v.1 y≠asepFiniteRangeArrowUpdate (b.1,some b.2) u.1 y}
theorem bulkMismatch_support (D:Finset Site) (x:Site) (V:Finset Site) (u:ASEPFiniteRangeMarkedState D):
    ∀η ξ:ActualPalmConfig,∀c:ASEPFiniteRangeCountRegister D,
      (∀y∈insert x V,η y=ξ y)→((η,c)∈bulkMismatch D x V u↔(ξ,c)∈bulkMismatch D x V u):=by
  intro η ξ c h
  change (c=u.2 ∧ η x≠u.1 x ∧ _)↔(c=u.2 ∧ ξ x≠u.1 x ∧ _)
  rw [h x (Finset.mem_insert_self _ _)]
  apply and_congr_right;intro hc
  apply and_congr_right;intro hx
  constructor <;> intro H b hb
  · obtain ⟨y,hy,he⟩:=H b hb
    exact ⟨y,hy,by change ξ y≠_;rw [←h y (Finset.mem_insert_of_mem hy)];exact he⟩
  · obtain ⟨y,hy,he⟩:=H b hb
    exact ⟨y,hy,by change η y≠_;rw [h y (Finset.mem_insert_of_mem hy)];exact he⟩
theorem bulkMismatch_cylinder (D:Finset Site) (x:Site) (V:Finset Site) (u:ASEPFiniteRangeMarkedState D):
    ASEPFiniteRangeMarkedCylinderSet D (bulkMismatch D x V u):=
  ⟨insert x V,bulkMismatch_support D x V u⟩
theorem noBulkMismatch_self (D:Finset Site) (x:Site) (V:Finset Site) (u:ASEPFiniteRangeMarkedState D):u∉bulkMismatch D x V u:=by
  simp [bulkMismatch]
theorem noBulkMismatch_arrow (D:Finset Site) (x:Site) (V:Finset Site) (u:ASEPFiniteRangeMarkedState D) (z:Site) (hz:z∈D) (a:Option Site):
    asepFiniteRangeMarkedArrowUpdate D (z,a) u∉bulkMismatch D x V u:=by
  intro H
  change (asepFiniteRangeMarkedArrowUpdate D (z,a) u).2=u.2 ∧
    (asepFiniteRangeMarkedArrowUpdate D (z,a) u).1 x≠u.1 x ∧ _ at H
  cases a with
  | none=>
    have hg:asepFiniteRangeArrowGate (z,none) u.1=true:=by
      by_contra! h
      exact H.2.1 (by simp [asepFiniteRangeMarkedArrowUpdate,h])
    let i:{z:Site//z∈D}:=⟨z,hz⟩
    have hc:=congrFun H.1 i
    rw [asepFiniteRangeMarkedArrowCount] at hc
    simp [i,hg] at hc
  | some a=>
    have henv:=asepFiniteRangeMarkedArrowEnvironment D (z,some a) u
    have hchg:asepFiniteRangeArrowUpdate (z,some a) u.1 x≠u.1 x:=by rw [←henv];exact H.2.1
    have hc:=bulkUpdate_change_candidate D z a x hz u.1 hchg
    obtain ⟨y,hy,he⟩:=H.2.2 (z,a) hc
    exact he (congrFun henv y)
theorem bulkMismatch_generator_zero (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site)
    (x:Site) (V:Finset Site) (u:ASEPFiniteRangeMarkedState D):
    asepFiniteRangeMarkedLocalGeneratorLinear D p S (fun v=>if v∈bulkMismatch D x V u then 1 else 0) u=0:=by
  change asepFiniteRangeMarkedLocalGenerator D p S (fun v=>if v∈bulkMismatch D x V u then 1 else 0) u=0
  unfold asepFiniteRangeMarkedLocalGenerator asepFiniteRangeMarkedArrowSum
  simp only [if_neg (noBulkMismatch_self D x V u)]
  simp only [mul_zero,sub_zero]
  apply Finset.sum_eq_zero
  intro z hz
  simp_rw [if_neg (noBulkMismatch_arrow D x V u z hz _)]
  simp
theorem bulkMismatch_transition_bound (D:Finset Site) (p:Site→ℝ) (hp:∀z,0≤p z) (x:Site) (V:Finset Site) (u:ASEPFiniteRangeMarkedState D)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑z∈D,p z))*t≤1/2):
    asepFiniteRangeMarkedTransitionMeasure D p hp t ht u (bulkMismatch D x V u)≤
    ENNReal.ofReal (((8*(∑z∈D,p z))*t)^2*actualPalmMarkedTaylorTailConstant (insert x V).card):=by
  let A:=bulkMismatch D x V u
  let F:=asepFiniteRangeMarkedSetIndicator D A (bulkMismatch_cylinder D x V u)
  have hF:(F.1:ASEPFiniteRangeMarkedObservable D)=fun v=>if v∈A then 1 else 0:=by funext v;rw [asepFiniteRangeMarkedSetIndicatorApply]
  have hf:asepFiniteRangeMarkedSupport D (insert x V) F.1:=by
    intro η ξ c h;rw [hF];change (if (η,c)∈bulkMismatch D x V u then (1:ℂ) else 0)=(if (ξ,c)∈bulkMismatch D x V u then 1 else 0);rw [bulkMismatch_support D x V u η ξ c h]
  have hnorm:‖F‖≤1:=by
    apply lp.norm_le_of_forall_le (by norm_num)
    intro v
    change ‖F.1 v‖≤1
    rw [hF]
    change ‖(if v∈A then (1:ℂ) else 0)‖≤1
    split_ifs <;> simp
  have H:=asepFiniteRangeMarkedFiniteSupportSemigroupTaylorError D p hp (insert x V).card (insert x V) (by omega) F hf t ht hsmall u
  dsimp only at H
  have hF0:F.1 u=0:=by rw [hF];exact if_neg (noBulkMismatch_self D x V u)
  have hL:asepFiniteRangeMarkedLocalGeneratorLinear D p (fun i=>actualPalmBulkAffectedSites (insert x V) i) F.1 u=0:=by rw [hF];exact bulkMismatch_generator_zero D p _ x V u
  rw [hF0,hL,mul_zero,sub_zero,sub_zero] at H
  have hC:0≤actualPalmMarkedTaylorTailConstant (insert x V).card:=actualPalmMarkedTaylorTailConstantNonneg _
  change asepFiniteRangeMarkedTransitionMeasure D p hp t ht u A≤_
  rw [asepFiniteRangeMarkedTransitionCylinder D p hp t ht u A (bulkMismatch_cylinder D x V u)]
  apply ENNReal.ofReal_le_ofReal
  exact (Complex.re_le_norm _).trans (H.trans (by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)) hC).trans_eq (by ring)))
#print axioms bulkMismatch_support
#print axioms bulkMismatch_cylinder
#print axioms noBulkMismatch_self
#print axioms noBulkMismatch_arrow
#print axioms bulkMismatch_generator_zero
#print axioms bulkMismatch_transition_bound
end
end ASEP1D
