import ASEPActualTwoPinUnrestrictedWeightedIntegral
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def twoPinCloudEquiv (a b:Site) (hab:a≠b):
    {A:Finset Site//a∉A∧b∉A}≃{B:Finset Site//a∈B∧b∈B}:=by
  classical
  refine ⟨fun A=>⟨insert b (insert a A.val),by simp [hab]⟩,fun B=>⟨(B.val.erase b).erase a,by simp [hab,hab.symm]⟩,?_,?_⟩
  · intro A
    apply Subtype.ext
    have h:b∉insert a A.val:=by simp [hab.symm,A.property.2]
    change ((insert b (insert a A.val)).erase b).erase a=A.val
    rw [Finset.erase_insert h,Finset.erase_insert A.property.1]
  · intro B
    apply Subtype.ext
    have h:a∈B.val.erase b:=Finset.mem_erase.mpr ⟨hab,B.property.1⟩
    change insert b (insert a ((B.val.erase b).erase a))=B.val
    rw [Finset.insert_erase h,Finset.insert_erase B.property.2]

theorem actualTwoPinCloudMass_eq (m:ℕ) (g:Finset Site→ℂ) (a b:Site) (hab:a≠b):
    homogeneousSqMass m (pinSlice a (pinSlice b g))=complexPinMass (m+2) g a b:=by
  classical
  let f:=fun A:Finset Site=>if A.card=m then ENNReal.ofReal (‖pinSlice a (pinSlice b g) A‖^2) else 0
  let h:=fun B:Finset Site=>if B.card=m+2∧a∈B∧b∈B then ENNReal.ofReal (‖g B‖^2) else 0
  have hf:Function.support f⊆{A:Finset Site|a∉A∧b∉A}:=by
    intro A ha
    by_contra he
    change ¬(a∉A∧b∉A) at he
    have hbad:a∈A∨b∈A:=by tauto
    rcases hbad with ha'|hb'
    · exact ha (by unfold f pinSlice;rw [if_pos ha'];simp)
    · by_cases ha':a∈A
      · exact ha (by unfold f pinSlice;rw [if_pos ha'];simp)
      · have hb'':b∈insert a A:=Finset.mem_insert_of_mem hb'
        exact ha (by unfold f pinSlice;rw [if_neg ha',if_pos hb''];simp)
  have hh:Function.support h⊆{B:Finset Site|a∈B∧b∈B}:=by
    intro B hB
    by_contra hB'
    exact hB (by unfold h;rw [if_neg (by tauto)])
  change (∑' A,f A)=∑' B,h B
  rw [←tsum_subtype_eq_of_support_subset hf,←tsum_subtype_eq_of_support_subset hh]
  change (∑' A:{A:Finset Site//a∉A∧b∉A},f A.val)=∑' B:{B:Finset Site//a∈B∧b∈B},h B.val
  rw [←(twoPinCloudEquiv a b hab).tsum_eq (fun B:{B:Finset Site//a∈B∧b∈B}=>h B.val)]
  apply tsum_congr
  intro A
  have hba:b∉insert a A.val:=by simp [hab.symm,A.property.2]
  have hc:(insert b (insert a A.val)).card=A.val.card+2:=by rw [Finset.card_insert_of_notMem hba,Finset.card_insert_of_notMem A.property.1]
  change f A.val=h (insert b (insert a A.val))
  unfold f h pinSlice
  rw [if_neg A.property.1,if_neg hba,hc]
  simp [hab]

theorem actualLowTwoPinAnchoredTrace (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (a b:Site) (hab:a≠b)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy (m+2) g≠⊤):
    complexPinMass (m+2) (actualPhysicalBallProjection (m+2) (by omega) δ g hg) a b≤
      ((m+1:ℕ):ℝ≥0∞)*((m+2:ℕ):ℝ≥0∞)*ENNReal.ofReal (15*δ*Real.log (2+((m+2:ℕ):ℝ)/δ))*
        ((36000*((m+2:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+2) g):=by
  rw [←actualTwoPinCloudMass_eq m _ a b hab]
  exact actualLowTwoPinCloudTrace m δ hδ hδ1 a b g hg hE

theorem actualUnrestrictedTwoPinAnchoredTrace (m:ℕ) (a b:Site) (hab:a≠b)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy (m+2) g≠⊤):
    complexPinMass (m+2) g a b≤
      ((m+1:ℕ):ℝ≥0∞)*((m+2:ℕ):ℝ≥0∞)*ENNReal.ofReal (15*Real.log (2+((m+2:ℕ):ℝ)))*
        ((36000*((m+2:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+2) g):=by
  rw [←actualTwoPinCloudMass_eq m _ a b hab]
  exact actualUnrestrictedTwoPinCloudTrace m a b g hg hE

#print axioms actualTwoPinCloudMass_eq
#print axioms actualLowTwoPinAnchoredTrace
#print axioms actualUnrestrictedTwoPinAnchoredTrace
end
end ASEPTwoPin
