import ASEPActualPalmCommonPinSingleShift
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualSinglePinMassBound (n:ℕ) (a:Site) (g:Finset Site→ℂ):
    homogeneousSqMass n (pinSlice a g)≤
      ∑' B:Finset Site,if B.card=n+1∧a∈B then ENNReal.ofReal (‖g B‖^2) else 0:=by
  unfold homogeneousSqMass
  let f:=fun B:Finset Site=>if B.card=n then ENNReal.ofReal (‖pinSlice a g B‖^2) else 0
  have hs:Function.support f⊆{B:Finset Site|a∉B}:=by
    intro B hB
    by_contra he
    have ha:a∈B:=by simpa using he
    exact hB (by simp [f,pinSlice,ha])
  change (∑'B,f B)≤_
  rw [←tsum_subtype_eq_of_support_subset hs]
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective (insert_injective_away a) _)
  apply ENNReal.tsum_le_tsum;intro B
  have ha:a∉B.val:=B.property
  unfold f pinSlice
  rw [if_neg ha,Finset.card_insert_of_notMem ha]
  by_cases h:B.val.card=n
  · simp [h]
  · simp [h]

theorem actualCommonPinHighChildTrace (n:ℕ) (a:Site) (δ:ℝ) (hδ:0<δ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy (n+1) g≠⊤):
    homogeneousSqMass n (pinSlice a (actualPhysicalHighProjection (n+1) (by omega) δ g hg))≤
      4*ENNReal.ofReal (40*Real.log (2+((n+1:ℕ):ℝ)/δ))*complexExchangeEnergy (n+1) g:=by
  let H:=actualPhysicalHighProjection (n+1) (by omega) δ g hg
  let hH:=actualPhysicalHighProjectionL2 (n+1) (by omega) δ g hg
  have hHE:=actualHighProjectionEnergyBound (n+1) (by omega) δ g hg
  have hf:complexExchangeEnergy (n+1) H≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hE) hHE
  have h:=actualOnePinHighFourierLog (n+1) (by omega) H hH δ hδ hf (actualPhysicalHighProjection_support (n+1) (by omega) δ g hg) a
  exact (actualSinglePinMassBound n a H).trans (h.trans ((mul_le_mul_left' hHE _).trans_eq (by ring)))

theorem actualCommonPinHighChildSingleShiftBound (n:ℕ) (a:Site) (p:Fin 2→ℤ)
    (hp:∃j:Fin 2,p=Pi.single j 1∨p= -(Pi.single j 1)) (δ:ℝ) (hδ:0<δ)
    (u v:Finset Site→ℂ) (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2)
    (hU:∀ B,B.card≠n→u B=0) (hV:∀ B,B.card≠n+1→v B=0)
    (hE:complexExchangeEnergy (n+1) v≠⊤):
    ENNReal.ofReal (‖actualCommonPinSingleShift a p u (actualPhysicalHighProjection (n+1) (by omega) δ v hv)‖^2)≤
      (4*ENNReal.ofReal (40*Real.log (2+((n+1:ℕ):ℝ)/δ))*complexExchangeEnergy (n+1) v)*
        ((n:ℝ≥0∞)*complexExchangeEnergy n u):=by
  let H:=actualPhysicalHighProjection (n+1) (by omega) δ v hv
  have hc:∀ B,B.card≠n+1→H B=0:=by
    intro B hB
    unfold H actualPhysicalHighProjection
    rw [hV B hB,actualPhysicalBallProjection_homogeneous _ _ _ _ _ B hB,sub_self]
  exact (actualCommonPinSingleShiftMassBound n a p u H hu (actualPhysicalHighProjectionL2 _ _ _ _ _) hU hc).trans
    (mul_le_mul' (actualCommonPinHighChildTrace n a δ hδ v hv hE) (actualOrdinaryUnitShiftMass n p hp u))

#print axioms actualSinglePinMassBound
#print axioms actualCommonPinHighChildTrace
#print axioms actualCommonPinHighChildSingleShiftBound
end
end ASEPTwoPin
