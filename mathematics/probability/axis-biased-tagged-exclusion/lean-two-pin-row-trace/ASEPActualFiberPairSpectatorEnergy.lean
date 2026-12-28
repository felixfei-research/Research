import ASEPActualFiberPairGradientGeometry
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualPairActiveTerm (n:ℕ) (f:Finset Site→ℂ) (e:MarkedEdge):ℝ≥0∞:=by
  classical exact if neighbor e.1.1 e.1.2∧e.2.card=n∧(0,0)∈e.2∧e.1.1∈e.2∧e.1.2∉e.2∧e.1.1≠(0,0)∧e.1.2≠(0,0)
    then fullMarkedMass n f e else 0

def actualMarkedSpectatorMass (n:ℕ) (f:Finset Site→ℂ) (a:ActualMarkedSpectator):ℝ≥0∞:=by
  classical exact if (0,0)∈a.1.val.2∧a.1.val.2.card=n then fullMarkedMass n f a.1.val else 0

theorem actualPairSpectatorEnergy (n:ℕ) (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hc:∀ k,‖χ k‖=1):
    (∑' e:MarkedEdge,actualPairActiveTerm n f e)≤((n-1:ℕ):ℝ≥0∞)*actualFiberEnergy n f:=by
  classical
  let S:Set MarkedEdge:={e|neighbor e.1.1 e.1.2∧e.2.card=n∧(0,0)∈e.2∧e.1.1∈e.2∧e.1.2∉e.2∧e.1.1≠(0,0)∧e.1.2≠(0,0)}
  have hs:Function.support (actualPairActiveTerm n f)⊆S:=by
    intro e he
    by_contra H
    change ¬(neighbor e.1.1 e.1.2∧e.2.card=n∧(0,0)∈e.2∧e.1.1∈e.2∧e.1.2∉e.2∧e.1.1≠(0,0)∧e.1.2≠(0,0)) at H
    exact he (by simp [actualPairActiveTerm,H])
  rw [←tsum_subtype_eq_of_support_subset hs]
  change (∑' e:ActualPairActive n,actualPairActiveTerm n f e.val)≤_
  have he:∀ e:ActualPairActive n,actualPairActiveTerm n f e.val=actualMarkedSpectatorMass n f (actualPairSpectator n e):=by
    intro e
    unfold actualPairActiveTerm actualMarkedSpectatorMass
    rw [if_pos e.property]
    have h0:(0,0)∈(actualPairSpectator n e).1.val.2:=jointMarkedBase_active n e
    have hcard:(actualPairSpectator n e).1.val.2.card=n:=(jointShiftCloud_card _ _).trans e.property.2.1
    rw [if_pos ⟨h0,hcard⟩]
    exact (fullMarkedMass_covariant n χ f hf hc e.val (-jointMarkedOffset e.val)).symm
  simp_rw [he]
  apply (ENNReal.tsum_comp_le_tsum_of_injective (actualPairSpectator_inj n) _).trans
  unfold actualFiberEnergy
  rw [ENNReal.tsum_sigma (f:=fun (A:JointMarkedBase) (s:{s:Site//s∈A.val.2.erase (0,0)})=>actualMarkedSpectatorMass n f ⟨A,s⟩),←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro A
  unfold actualMarkedSpectatorMass
  by_cases H:(0,0)∈A.val.2∧A.val.2.card=n
  · simp only [if_pos H]
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,Finset.card_erase_of_mem H.1,H.2,nsmul_eq_mul]
  · simp [H]

#print axioms actualPairSpectatorEnergy
end
end ASEPTwoPin
