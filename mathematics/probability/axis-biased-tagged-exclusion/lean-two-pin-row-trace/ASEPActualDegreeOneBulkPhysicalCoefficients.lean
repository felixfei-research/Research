import ASEPActualDegreeOneCloudTrueEnergyCauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualDegreeOneBulkDiff (a b:Site) (hab:a≠b) (u:JointOrbitSeq) (B:Finset Site):
    actualCloudPermutation (Equiv.swap a b) (actualDegreeOneCloudCoeff u) B-actualDegreeOneCloudCoeff u B=
      if B={a} then u (actualPalmSiteIndex b)-u (actualPalmSiteIndex a)
      else if B={b} then -(u (actualPalmSiteIndex b)-u (actualPalmSiteIndex a)) else 0:=by
  unfold actualCloudPermutation
  rw [Equiv.symm_swap]
  change actualDegreeOneCloudCoeff u (swapSet a b B)-actualDegreeOneCloudCoeff u B=_
  by_cases hc:B.card=1
  · obtain ⟨x,rfl⟩:=Finset.card_eq_one.mp hc
    have hs:swapSet a b ({x}:Finset Site)={Equiv.swap a b x}:=by simp [swapSet]
    rw [hs,actualDegreeOneCloudCoeff_singleton,actualDegreeOneCloudCoeff_singleton]
    by_cases ha:x=a
    · subst x;simp
    by_cases hb:x=b
    · subst x; simp [Ne.symm hab]
    · simp [ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]
  · have hca:B≠{a}:=by intro h;apply hc;simp [h]
    have hcb:B≠{b}:=by intro h;apply hc;simp [h]
    simp [actualDegreeOneCloudCoeff,hc,hca,hcb,swapSet_card]

theorem actualDegreeOneBulkDirectedEndpoints (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a b:Site) (hab:a≠b) (u:JointOrbitSeq):
    let d:=u (actualPalmSiteIndex b)-u (actualPalmSiteIndex a)
    let s:ℂ:=Real.sqrt (ρ*(1-ρ))
    let F:=actualBulkDirectedMarkOperator ρ a b (actualDegreeOneCloudCoeff u)
    F ∅=s*d ∧ F {a}=(1-(ρ:ℂ))*d ∧ F {b}=-(ρ:ℂ)*d ∧ F {a,b}=-s*d:=by
  dsimp only
  unfold actualBulkDirectedMarkOperator actualBulkDirectedRateBlock actualOccupiedBlock
  simp_rw [actualDegreeOneBulkDiff a b hab u]
  let d:=u (actualPalmSiteIndex b)-u (actualPalmSiteIndex a)
  let s:ℂ:=Real.sqrt (ρ*(1-ρ))
  let H:Finset Site→ℂ:=fun B=>if B={a} then d else if B={b} then -d else 0
  have hS:s^2=(ρ:ℂ)*(1-(ρ:ℂ)):=by
    dsimp [s]
    rw [←Complex.ofReal_pow,Real.sq_sqrt (mul_nonneg hρ (sub_nonneg.mpr hρ1))]
    push_cast
    rfl
  have h0:H ∅=0:=by
    have h1:(∅:Finset Site)≠{a}:=by intro h;have hh:=congrArg Finset.card h;simp at hh
    have h2:(∅:Finset Site)≠{b}:=by intro h;have hh:=congrArg Finset.card h;simp at hh
    simp [H,h1,h2]
  have ha:H {a}=d:=by simp [H]
  have hb:H {b} = -d:=by simp [H,hab,Ne.symm hab]
  have hp:H {a,b}=0:=by
    have h1:({a,b}:Finset Site)≠{a}:=by intro h; have h':b∈({a}:Finset Site):=h ▸ (by simp: b∈({a,b}:Finset Site));exact hab (Finset.mem_singleton.mp h').symm
    have h2:({a,b}:Finset Site)≠{b}:=by intro h;have h':a∈({b}:Finset Site):=h ▸ (by simp:a∈({a,b}:Finset Site));exact hab (Finset.mem_singleton.mp h')
    simp [H,h1,h2]
  let G:=actualVacancyBlock ρ b H
  have g0:G ∅=s*d:=by
    unfold G
    rw [actualVacancyBlock_empty _ _ _ _ (by simp),h0]
    simp only [show insert b (∅:Finset Site)={b} by rfl,hb]
    change (1-(ρ:ℂ))*0-s*(-d)=_
    ring
  have ga:G {a}=(1-(ρ:ℂ))*d:=by
    unfold G
    rw [actualVacancyBlock_empty _ _ _ _ (by simp [hab,Ne.symm hab]),ha,show insert b ({a}:Finset Site)={a,b} by ext x;simp [or_comm],hp]
    ring
  have gb:G {b}=-(ρ:ℂ)*d:=by
    unfold G
    rw [actualVacancyBlock_occ _ _ _ _ (by simp),hb,Finset.erase_singleton,h0]
    ring
  have gp:G {a,b}=-s*d:=by
    unfold G
    rw [actualVacancyBlock_occ _ _ _ _ (by simp),hp,show ({a,b}:Finset Site).erase b={a} by
      ext x
      simp
      constructor
      · tauto
      · intro hh
        subst x
        exact ⟨hab,Or.inl rfl⟩,ha]
    change (ρ:ℂ)*0-s*d=_
    ring
  change G ∅-actualVacancyBlock ρ a G ∅=s*d ∧ G {a}-actualVacancyBlock ρ a G {a}=(1-(ρ:ℂ))*d ∧
    G {b}-actualVacancyBlock ρ a G {b}=-(ρ:ℂ)*d ∧ G {a,b}-actualVacancyBlock ρ a G {a,b}=-s*d
  constructor
  · rw [actualVacancyBlock_empty _ _ _ _ (by simp),g0,show insert a (∅:Finset Site)={a} by rfl,ga]
    change s*d-((1-(ρ:ℂ))*(s*d)-s*((1-(ρ:ℂ))*d))=_
    ring
  constructor
  · rw [actualVacancyBlock_occ _ _ _ _ (by simp),ga,Finset.erase_singleton,g0]
    change (1-(ρ:ℂ))*d-((ρ:ℂ)*((1-(ρ:ℂ))*d)-s*(s*d))=_
    linear_combination d*hS
  constructor
  · rw [actualVacancyBlock_empty _ _ _ _ (by simp [hab]),gb,gp]
    change -(ρ:ℂ)*d-((1-(ρ:ℂ))*(-(ρ:ℂ)*d)-s*(-s*d))=_
    linear_combination -d*hS
  · rw [actualVacancyBlock_occ _ _ _ _ (by simp),gp,show ({a,b}:Finset Site).erase a={b} by ext x;simp [hab,Ne.symm hab],gb]
    change -s*d-((ρ:ℂ)*(-s*d)-s*(-(ρ:ℂ)*d))=_
    ring

#print axioms actualDegreeOneBulkDiff
#print axioms actualDegreeOneBulkDirectedEndpoints
end
end ASEPTwoPin
