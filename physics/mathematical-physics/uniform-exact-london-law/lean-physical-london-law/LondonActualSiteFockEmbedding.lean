import LondonActualFiniteFockCCR
namespace LondonLower
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 18000000
set_option linter.unusedSectionVars false
variable {S ι:Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]

/-- A product of cell vacuum/excitation bases, with at most one mode
occupied at each physical site. -/
def LondonSiteOccupation (home:ι→S):= {c:S→Option ι // ∀s i,c s=some i→home i=s}
noncomputable instance (home:ι→S):Fintype (LondonSiteOccupation home):=by
  classical
  unfold LondonSiteOccupation
  exact Fintype.ofFinite _
noncomputable instance (home:ι→S):DecidableEq (LondonSiteOccupation home):=Classical.decEq _

def londonSiteOccMap (home:ι→S)(c:LondonSiteOccupation home)(i:ι):Fin 3:=
  if c.val (home i)=some i then 1 else 0

lemma london_site_occ_one (home:ι→S)(c:LondonSiteOccupation home)(i:ι):
    londonSiteOccMap home c i=1↔c.val (home i)=some i:=by
  unfold londonSiteOccMap
  split <;> simp_all

lemma london_site_occ_binary (home:ι→S)(c:LondonSiteOccupation home)(i:ι):
    londonSiteOccMap home c i=0∨londonSiteOccMap home c i=1:=by
  unfold londonSiteOccMap
  split <;> simp

lemma london_site_occ_inj (home:ι→S):Function.Injective (londonSiteOccMap home):=by
  intro c d h
  apply Subtype.ext
  funext s
  cases hc:c.val s with
  | none=>
    cases hd:d.val s with
    | none=>rfl
    | some i=>
      exfalso
      have hdi:=d.property s i hd
      have H: londonSiteOccMap home d i=1:=(london_site_occ_one home d i).2 (by rw [hdi,hd])
      rw [←h] at H
      have Hc:=(london_site_occ_one home c i).1 H
      rw [hdi,hc] at Hc
      contradiction
  | some i=>
    have hci:=c.property s i hc
    have H:londonSiteOccMap home c i=1:=(london_site_occ_one home c i).2 (by rw [hci,hc])
    rw [h] at H
    have Hd:=(london_site_occ_one home d i).1 H
    rw [hci] at Hd
    exact Hd.symm

def londonFockLift (home:ι→S)(F:LondonSiteOccupation home→ℝ)(n:ι→Fin 3):ℝ:=
  ∑c:LondonSiteOccupation home,if londonSiteOccMap home c=n then F c else 0

lemma london_fock_lift_on (home:ι→S)(F:LondonSiteOccupation home→ℝ)(c:LondonSiteOccupation home):
    londonFockLift home F (londonSiteOccMap home c)=F c:=by
  unfold londonFockLift
  rw [Finset.sum_eq_single c]
  · simp
  · intro d _ hd
    exact if_neg (fun H=>hd (london_site_occ_inj home H))
  · simp

lemma london_fock_lift_off (home:ι→S)(F:LondonSiteOccupation home→ℝ)(n:ι→Fin 3)
    (h:¬∃c:LondonSiteOccupation home,londonSiteOccMap home c=n):
    londonFockLift home F n=0:=by
  unfold londonFockLift
  apply Finset.sum_eq_zero
  intro c _
  exact if_neg (fun H=>h ⟨c,H⟩)

lemma london_fock_lift_binary (home:ι→S)(F:LondonSiteOccupation home→ℝ)(n:ι→Fin 3)(i:ι)(h:n i=2):
    londonFockLift home F n=0:=by
  apply london_fock_lift_off home F n
  rintro ⟨c,hc⟩
  have H:=london_site_occ_binary home c i
  rw [hc,h] at H
  rcases H with H|H <;> omega

lemma london_fock_lift_weighted (home:ι→S)(F:LondonSiteOccupation home→ℝ)(w:(ι→Fin 3)→ℝ):
    (∑n:(ι→Fin 3),w n*(londonFockLift home F n)^2)=
      ∑c:LondonSiteOccupation home,w (londonSiteOccMap home c)*(F c)^2:=by
  have E(n:ι→Fin 3):w n*(londonFockLift home F n)^2=
      ∑c:LondonSiteOccupation home,if londonSiteOccMap home c=n then w n*(F c)^2 else 0:=by
    by_cases h:∃c:LondonSiteOccupation home,londonSiteOccMap home c=n
    · obtain ⟨c,rfl⟩:=h
      rw [london_fock_lift_on,Finset.sum_eq_single c]
      · simp
      · intro d _ hd
        exact if_neg (fun H=>hd (london_site_occ_inj home H))
      · simp
    · rw [london_fock_lift_off home F n h]
      simp only [zero_pow (by norm_num:2≠0),mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro c _
      exact if_neg (fun H=>h ⟨c,H⟩)
  simp_rw [E]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single (londonSiteOccMap home c)]
  · simp
  · intro n _ hn
    exact if_neg (Ne.symm hn)
  · simp

/-- Exact isometric embedding into finite occupation-number coefficients,
where the same local site cannot be occupied by two distinct modes. -/
theorem actual_london_site_fock_mass (home:ι→S)(F:LondonSiteOccupation home→ℝ):
    euclidSq (londonFockLift home F)=euclidSq F ∧
      (∀n:ι→Fin 3,∀i:ι,n i=2→londonFockLift home F n=0) ∧
      (∀n:ι→Fin 3,∀i j:ι,i≠j→home i=home j→n i=1→n j=1→londonFockLift home F n=0):=by
  constructor
  · unfold euclidSq
    simpa only [one_mul] using london_fock_lift_weighted home F (fun _=>1)
  constructor
  · exact london_fock_lift_binary home F
  · intro n i j hij hsite hi hj
    apply london_fock_lift_off home F n
    rintro ⟨c,hc⟩
    have HI:=(london_site_occ_one home c i).1 (show londonSiteOccMap home c i=1 by rw [hc,hi])
    have HJ:=(london_site_occ_one home c j).1 (show londonSiteOccMap home c j=1 by rw [hc,hj])
    rw [hsite,HJ] at HI
    exact hij (Option.some.inj HI.symm)

#print axioms actual_london_site_fock_mass
end
end LondonLower
