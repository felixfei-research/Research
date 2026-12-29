import ASEPActualPalmStripCycleTrueGraphSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualCloudDegreeRestrictionEnergy (g:Finset Site→ℂ) (n:ℕ):
    complexExchangeEnergy n (actualCloudDegreeRestriction g n)=complexExchangeEnergy n g:=by
  unfold complexExchangeEnergy
  apply tsum_congr;intro e
  split_ifs with h
  · simp [actualCloudDegreeRestriction,h.2,swapSet_card]
  · rfl

theorem actualGlobalReferenceExchangeEnergyRaw (g:GlobalCloudL2):
    actualGlobalReferenceExchangeEnergy g=∑'n:ℕ,complexExchangeEnergy n g:=by
  unfold actualGlobalReferenceExchangeEnergy
  simp_rw [actualCloudDegreeRestrictionEnergy]

theorem actualPackedCutoffLpReferenceEnergy (p:ℕ→UnitTorus2→ℝ) (hp:∀n,Measurable (p n)) (hb:∀n z,0≤p n z∧p n z≤1)
    (g:GlobalCloudL2):
    actualGlobalReferenceExchangeEnergy (actualPackedCutoffLp p hp hb g)≤actualGlobalReferenceExchangeEnergy g:=by
  let hg:Summable fun B=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num)
  simp_rw [actualGlobalReferenceExchangeEnergyRaw]
  apply ENNReal.tsum_le_tsum
  intro n
  have h:complexExchangeEnergy n (actualPackedCutoffLp p hp hb g)=
    complexExchangeEnergy n (actualDegreeBoundedCutoff n (p n) (hp n) (hb n) g hg):=by
    unfold complexExchangeEnergy
    apply tsum_congr;intro e
    split_ifs with he
    · change ENNReal.ofReal (‖actualPackedCutoff p hp hb g hg e.2-
        actualPackedCutoff p hp hb g hg (swapSet e.1.1 e.1.2 e.2)‖^2)=_
      simp [actualPackedCutoff,he.2,swapSet_card]
    · rfl
  rw [h]
  exact actualDegreeBoundedCutoffEnergy n (p n) (hp n) (hb n) g hg

theorem actualPackedCutoffLpReferenceEnergyStrong (p:ℕ→ℕ→UnitTorus2→ℝ) (hp:∀i n,Measurable (p i n))
    (hb:∀i n z,0≤p i n z∧p i n z≤1) (hlim:∀n,∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>p i n z) atTop (𝓝 1))
    (g:GlobalCloudL2) (hE:actualGlobalReferenceExchangeEnergy g≠⊤):
    Tendsto (fun i=>actualGlobalReferenceExchangeEnergy (actualPackedCutoffLp (p i) (hp i) (hb i) g-g)) atTop (𝓝 0):=by
  let hg:Summable fun B=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num)
  rw [actualGlobalReferenceExchangeEnergyRaw] at hE
  have H:=actualGlobalDegreeBoundedCutoffEnergyStrong p hp hb hlim (fun _=>g) (fun _=>hg) hE
  have he:∀i,actualGlobalReferenceExchangeEnergy (actualPackedCutoffLp (p i) (hp i) (hb i) g-g)=
    ∑' n,complexExchangeEnergy n (fun B=>actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) g hg B-g B):=by
    intro i
    rw [actualGlobalReferenceExchangeEnergyRaw]
    apply tsum_congr;intro n
    unfold complexExchangeEnergy
    apply tsum_congr;intro e
    split_ifs with he
    · rw [lp.coeFn_sub]
      change ENNReal.ofReal (‖actualPackedCutoff (p i) (hp i) (hb i) g hg e.2-g e.2-
         (actualPackedCutoff (p i) (hp i) (hb i) g hg (swapSet e.1.1 e.1.2 e.2)-g (swapSet e.1.1 e.1.2 e.2))‖^2)=_
      simp [actualPackedCutoff,he.2,swapSet_card]
    · rfl
  simp_rw [he]
  exact H

#print axioms actualPackedCutoffLpReferenceEnergy
#print axioms actualPackedCutoffLpReferenceEnergyStrong
end
end ASEPTwoPin
