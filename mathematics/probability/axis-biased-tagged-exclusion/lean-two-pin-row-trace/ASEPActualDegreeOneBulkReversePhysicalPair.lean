import ASEPActualDegreeOneBulkPhysicalPairDefectDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualDegreeOneUnsqueezedEdge (E:Site→Site→ℂ) (v x:Site):ℂ:=
  if x=0∨x= -v then 0 else E (squeezeSite x) (squeezeSite (x+v))

theorem actualDegreeOneSqueezedUnsqueezedSum (E:Site→Site→ℂ) (v:Site):
    (∑'a:Site,actualDegreeOneSqueezedEdge E v a)=(∑'x:Site,actualDegreeOneUnsqueezedEdge E v x):=by
  have hi:Function.Injective unSqueezeSite:=by intro a b h;exact (squeeze_unSqueeze a).symm.trans ((congrArg squeezeSite h).trans (squeeze_unSqueeze b))
  have hs:Function.support (actualDegreeOneUnsqueezedEdge E v)⊆Set.range unSqueezeSite:=by
    intro x hx
    have h0:x≠0:=by intro h;subst x;apply hx;simp [actualDegreeOneUnsqueezedEdge]
    exact ⟨squeezeSite x,unSqueeze_squeeze x h0⟩
  rw [←hi.tsum_eq hs]
  apply tsum_congr
  intro a
  unfold actualDegreeOneUnsqueezedEdge actualDegreeOneSqueezedEdge
  have h:unSqueezeSite a≠0:=unSqueezeSite_nonzero a
  simp [h,squeeze_unSqueeze a]

theorem actualDegreeOneSqueezedReverseSum (E:Site→Site→ℂ) (hE:∀a b,E b a= -E a b) (v:Site):
    (∑'a:Site,actualDegreeOneSqueezedEdge E (-v) a)= -(∑'a:Site,actualDegreeOneSqueezedEdge E v a):=by
  rw [actualDegreeOneSqueezedUnsqueezedSum,actualDegreeOneSqueezedUnsqueezedSum,←(Equiv.addRight v).tsum_eq (actualDegreeOneUnsqueezedEdge E (-v)),←tsum_neg]
  apply tsum_congr
  intro x
  change actualDegreeOneUnsqueezedEdge E (-v) (x+v)= -actualDegreeOneUnsqueezedEdge E v x
  unfold actualDegreeOneUnsqueezedEdge
  have hh:(x+v=0∨x+v= - -v)↔x=0∨x= -v:=by
    rw [neg_neg]
    constructor
    · rintro (h|h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
      · exact Or.inl (add_right_cancel (show x+v=0+v by simpa using h))
    · rintro (rfl|rfl) <;> simp
  rw [if_congr hh rfl rfl]
  by_cases h:x=0∨x= -v
  · simp [h]
  · rw [if_neg h,if_neg h,add_neg_cancel_right,hE]

theorem actualDegreeOneHomogeneousReverseSum (E:Site→Site→ℂ) (hE:∀a b,E b a= -E a b) (v:Site):
    (∑'a:Site,E a (a+ -v))= -(∑'a:Site,E a (a+v)):=by
  rw [←(Equiv.addRight v).tsum_eq (fun a:Site=>E a (a+ -v)),←tsum_neg]
  apply tsum_congr
  intro x
  change E (x+v) (x+v+ -v)= -E x (x+v)
  rw [add_neg_cancel_right,hE]

theorem actualDegreeOneBulkPhysicalDefectAllDirections (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (u:JointOrbitSeq) (g:Finset Site→ℂ) (S:Finset (Finset Site))
    (hc:∀B∈S,B.card=2) (hs:∀B∉S,g B=0)
    (hU:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤) (hG:complexExchangeEnergy 2 g≠⊤):
    ∀v:Site,neighbor 0 v→
    ‖actualDegreeOneBulkPhysicalTestPair ρ v u g S-
      (Real.sqrt (ρ*(1-ρ)):ℂ)*actualBulkPhysicalPairing 1 v (actualDegreeOneCloudCoeff u) g‖^2≤
        1944*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 2 g).toReal:=by
  intro v hv
  have hclass:v=(1,0)∨v=(0,1)∨v= -(1,0)∨v= -(0,1):=by
    rcases v with ⟨x,y⟩
    change neighbor (0,0) (x,y) at hv
    simp [neighbor] at hv
    rcases hv with ⟨hx,hy⟩|⟨hy,hx⟩
    · subst x
      have hy':y=1∨y= -1:=by
        by_cases h:0≤y
        · rw [abs_of_nonneg h] at hy;omega
        · rw [abs_of_nonpos (by omega)] at hy;omega
      rcases hy' with rfl|rfl <;> norm_num
    · subst y
      have hx':x=1∨x= -1:=by
        by_cases h:0≤x
        · rw [abs_of_nonneg h] at hx;omega
        · rw [abs_of_nonpos (by omega)] at hx;omega
      rcases hx' with rfl|rfl <;> norm_num
  have hrev (w:Site) (hw:w≠0) (hew:w=(1,0)∨w=(0,1)):
      ‖actualDegreeOneBulkPhysicalTestPair ρ (-w) u g S-
        (Real.sqrt (ρ*(1-ρ)):ℂ)*actualBulkPhysicalPairing 1 (-w) (actualDegreeOneCloudCoeff u) g‖^2≤
          1944*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 2 g).toReal:=by
    have h:=actualDegreeOneBulkPhysicalDefectDual ρ hρ hρ1 u g S hc hs hU hG w hew
    rw [actualDegreeOneBulkPhysicalTestPairIdentity ρ hρ hρ1 _ (neg_ne_zero.mpr hw) u g S hc hs,actualDegreeOneHomogeneousPairIdentity _ (neg_ne_zero.mpr hw),
      actualDegreeOneSqueezedReverseSum _ (actualDegreeOneBulkEdgeRaisingReverse _ _),actualDegreeOneHomogeneousReverseSum _ (actualDegreeOneBulkEdgeRaisingReverse _ _)]
    rw [actualDegreeOneBulkPhysicalTestPairIdentity ρ hρ hρ1 w hw u g S hc hs,actualDegreeOneHomogeneousPairIdentity w hw] at h
    rw [show -(↑(Real.sqrt (ρ*(1-ρ))):ℂ)*(-(∑'a:Site,actualDegreeOneSqueezedEdge (actualDegreeOneBulkEdgeRaising (fun x=>u (actualPalmSiteIndex x)) g) w a))-
      (↑(Real.sqrt (ρ*(1-ρ))):ℂ)*(-(-(∑'a:Site,actualDegreeOneBulkEdgeRaising (fun x=>u (actualPalmSiteIndex x)) g a (a+w))))=
      -(-(↑(Real.sqrt (ρ*(1-ρ))):ℂ)*(∑'a:Site,actualDegreeOneSqueezedEdge (actualDegreeOneBulkEdgeRaising (fun x=>u (actualPalmSiteIndex x)) g) w a)-
      (↑(Real.sqrt (ρ*(1-ρ))):ℂ)*(-(∑'a:Site,actualDegreeOneBulkEdgeRaising (fun x=>u (actualPalmSiteIndex x)) g a (a+w)))) by ring,norm_neg]
    exact h
  rcases hclass with h|h|h|h
  · exact actualDegreeOneBulkPhysicalDefectDual ρ hρ hρ1 u g S hc hs hU hG v (Or.inl h)
  · exact actualDegreeOneBulkPhysicalDefectDual ρ hρ hρ1 u g S hc hs hU hG v (Or.inr h)
  · rw [h];exact hrev (1,0) (by decide) (Or.inl rfl)
  · rw [h];exact hrev (0,1) (by decide) (Or.inr rfl)

#print axioms actualDegreeOneSqueezedReverseSum
#print axioms actualDegreeOneHomogeneousReverseSum
#print axioms actualDegreeOneBulkPhysicalDefectAllDirections
end
end ASEPTwoPin
