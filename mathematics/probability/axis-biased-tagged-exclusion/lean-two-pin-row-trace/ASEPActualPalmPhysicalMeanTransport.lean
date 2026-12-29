import ASEPActualPalmOrdinaryTranslationSkewPair
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualCombinedMeanTransportSector (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (n:ℕ) (f g:GlobalCloudL2)
    (S:Finset (Finset Site)) (hf:∀B∉S,f B=0) (hg:∀B∉S,g B=0)
    (hc:∀B∈S,B.card=n) (hF:∀B,B.card≠n→f B=0):
    (∀ e v, (e=tyEquiv ∧ v=(0,1)) ∨ (e=horizontalShiftEquiv 1 ∧ v=(1,0)) →
      ENNReal.ofReal (‖actualHomogeneousPureBulkPair ρ v g f+
        (1-(ρ:ℂ))*actualOrdinaryTranslationSkewPair e f g-
        (ρ:ℂ)*actualOrdinaryTranslationSkewPair e f g‖^2) ≤
        ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2)*(4*(n:ℝ≥0∞)^2*complexExchangeEnergy n f*complexExchangeEnergy n g)):=by
  intro e v he
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have H:=actualVerticalPurePreserveSectorDiscrepancy ρ hρ hρ1 n f g S hf hg hc hF
    have Hs:actualVCollectiveSkew f g S= -actualOrdinaryTranslationSkewPair tyEquiv f g:=
      actualCollectiveSkewPair tyEquiv f g S hf hg
    rw [Hs] at H
    convert H using 4
    ring
  · have H:=actualHorizontalPurePreserveSectorDiscrepancy ρ hρ hρ1 n f g S hf hg hc hF
    have Hs:actualHorizontalCollectiveSkew f g S= -actualOrdinaryTranslationSkewPair (horizontalShiftEquiv 1) f g:=
      actualCollectiveSkewPair (horizontalShiftEquiv 1) f g S hf hg
    rw [Hs] at H
    convert H using 4
    ring

#print axioms actualCombinedMeanTransportSector
end
end ASEPTwoPin
