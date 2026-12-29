import ASEPActualPalmReferenceArrowCLM
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualPackedPositiveDegreeAgreement (q:ℕ→UnitTorus2→ℝ) (hq:∀n,Measurable (q n))
    (hb:∀n z,0≤q n z∧q n z≤1) (g h:GlobalCloudL2)
    (he:∀n:ℕ,∀hn:0<n,actualCloudDegreeLpRestriction h n=actualFixedCutoffLp n hn (q n) (hq _) (hb _) g):
    ∀B:Finset Site,B.Nonempty→h B=actualPackedCutoffLp q hq hb g B:=by
  intro B hB
  have hN:0<B.card:=Finset.card_pos.mpr hB
  have hh:=congrArg (fun f:GlobalCloudL2=>f B) (he B.card hN)
  change actualCloudDegreeRestriction h B.card B=actualPhysicalBoundedMultiplier B.card hN (q B.card) (hq _) (hb _) g (actualReferenceVecL2 g) B at hh
  rw [actualPackedCutoffLpCoe]
  simpa [actualCloudDegreeRestriction,actualDegreeBoundedCutoff,hN.ne',hB] using hh

theorem actualPalmPlateauReferenceContraction (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (q:ℕ→UnitTorus2→ℝ) (hq:∀n,Measurable (q n)) (hb:∀n z,0≤q n z∧q n z≤1)
    (a b:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (hb':b∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (he:∀n:ℕ,∀hn:0<n,actualCloudDegreeLpRestriction b.1 n=actualFixedCutoffLp n hn (q n) (hq _) (hb _) a.1):
    ‖actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy b hb'‖≤
      ‖actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy a ha‖:=by
  have h:=actualPackedPositiveDegreeAgreement q hq hb a.1 b.1 he
  have hArrow:=actualGlobalReferenceArrowSamePositiveDegrees b.1 (actualPackedCutoffLp q hq hb a.1) h
  have hE:actualGlobalReferenceExchangeEnergy b.1=actualGlobalReferenceExchangeEnergy (actualPackedCutoffLp q hq hb a.1):=by
    unfold actualGlobalReferenceExchangeEnergy
    rw [←actualGlobalReferenceArrowMass,←actualGlobalReferenceArrowMass,hArrow]
  have hEb:=hE.le.trans (actualPackedCutoffLpReferenceEnergy q hq hb a.1)
  have hEf:actualGlobalReferenceExchangeEnergy a.1≠⊤:=(actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a ha).1
  have hR:=ENNReal.toReal_mono hEf hEb
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [actualGlobalReferenceArrowGraphNormSq,actualGlobalReferenceArrowGraphNormSq]
  exact hR

theorem actualPalmPlateauReferenceContractionCompleted (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (q:ℕ→UnitTorus2→ℝ) (hq:∀n,Measurable (q n)) (hb:∀n z,0≤q n z∧q n z≤1)
    (R:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos→L[ℂ] ActualGlobalReferenceArrowL2)
    (hR:∀a:GlobalCloudL2×GlobalCloudL2,∀ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure,
      R ⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a ha⟩=
        actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy a ha)
    (J:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos→L[ℂ] (actualPalmCylinderGraph ρ p).topologicalClosure)
    (hJ:∀a:GlobalCloudL2×GlobalCloudL2,∀ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure,∀n:ℕ,∀hn:0<n,
      actualCloudDegreeLpRestriction (J ⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a ha⟩).1.1 n=
      actualFixedCutoffLp n hn (q n) (hq _) (hb _) a.1):
    ∀u,‖actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy (J u)‖≤‖R u‖:=by
  let K:=actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos
  let T:=actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy
  let U:K→L[ℂ] (ActualGlobalReferenceArrowL2×ActualGlobalReferenceArrowL2):=(T.comp J).prod R
  let A:Set (ActualGlobalReferenceArrowL2×ActualGlobalReferenceArrowL2):={v|‖v.1‖≤‖v.2‖}
  have hA:IsClosed A:=isClosed_le continuous_fst.norm continuous_snd.norm
  suffices h:∀u:K,U u∈A from h
  apply actualEnergyExtensionClosedProperty (actualPalmArrowGradientLinear ρ hρ hρ1 p hp hpos) U A hA
  intro a
  let v:K:=⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a.1 a.2,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a.1 a.2⟩
  change ‖T (J v)‖≤‖R v‖
  rw [hR]
  exact actualPalmPlateauReferenceContraction ρ hρ hρ1 p hp hpos hx hy q hq hb a.1 (J v).1 a.2 (J v).2 (hJ a.1 a.2)

#print axioms actualPackedPositiveDegreeAgreement
#print axioms actualPalmPlateauReferenceContraction
#print axioms actualPalmPlateauReferenceContractionCompleted
end
end ASEPTwoPin
