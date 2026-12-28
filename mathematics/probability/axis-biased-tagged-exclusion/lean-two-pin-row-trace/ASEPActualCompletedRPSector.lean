import ASEPActualCompletedLowRP
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

structure ActualEnergySequence (n:ℕ) where
  coeff:ℕ→Finset Site→ℂ
  l2:∀ k,Summable fun B=>‖coeff k B‖^2
  homogeneous:∀ k B,B.card≠n→coeff k B=0
  finiteEnergy:∀ k,complexExchangeEnergy n (coeff k)≠⊤
  cauchy:actualEnergyCauchy n coeff

def actualEnergySequenceBall (n:ℕ) (hn:0<n) (δ:ℝ) (f:ActualEnergySequence n):ActualEnergySequence n where
  coeff:=fun k=>actualPhysicalBallProjection n hn δ (f.coeff k) (f.l2 k)
  l2:=fun k=>actualPhysicalBallL2 n hn δ (f.coeff k) (f.l2 k)
  homogeneous:=fun k=>actualPhysicalBallProjection_homogeneous n hn δ (f.coeff k) (f.l2 k)
  finiteEnergy:=fun k=>ne_top_of_le_ne_top (f.finiteEnergy k) (actualPhysicalBallEnergyContraction n hn δ (f.coeff k) (f.l2 k))
  cauchy:=actualBall_energyCauchy n hn δ f.coeff f.l2 f.cauchy

def actualEnergySequenceValue (n:ℕ) (f:ActualEnergySequence n):ℝ≥0∞:=
  Classical.choose (actualEnergyLimit_exists n f.coeff f.finiteEnergy f.cauchy)

theorem actualEnergySequenceValue_spec (n:ℕ) (f:ActualEnergySequence n):
    actualEnergySequenceValue n f≠⊤ ∧ Tendsto (fun k=>complexExchangeEnergy n (f.coeff k)) atTop (𝓝 (actualEnergySequenceValue n f)):=
  Classical.choose_spec (actualEnergyLimit_exists n f.coeff f.finiteEnergy f.cauchy)

def actualEnergySequenceRP (n:ℕ) (hn:0<n) (f g:ActualEnergySequence n):ℂ:=
  Classical.choose (actualRPCompletion_exists n hn f.coeff g.coeff f.l2 g.l2 f.homogeneous g.homogeneous f.finiteEnergy g.finiteEnergy f.cauchy g.cauchy)

theorem actualEnergySequenceRP_spec (n:ℕ) (hn:0<n) (f g:ActualEnergySequence n):
    Tendsto (fun k=>actualRPFormL2 (f.coeff k) (g.coeff k)) atTop (𝓝 (actualEnergySequenceRP n hn f g)):=
  Classical.choose_spec (actualRPCompletion_exists n hn f.coeff g.coeff f.l2 g.l2 f.homogeneous g.homogeneous f.finiteEnergy g.finiteEnergy f.cauchy g.cauchy)

theorem actualEnergySequenceRP_congr (n:ℕ) (hn:0<n) (f f' g g':ActualEnergySequence n)
    (hf:actualEnergyEquivalent n f.coeff f'.coeff) (hg:actualEnergyEquivalent n g.coeff g'.coeff):
    actualEnergySequenceRP n hn f g=actualEnergySequenceRP n hn f' g':=
  actualRPCompletion_independent n hn f.coeff f'.coeff g.coeff g'.coeff f.l2 f'.l2 g.l2 g'.l2
    f.homogeneous f'.homogeneous g.homogeneous g'.homogeneous f'.finiteEnergy g.finiteEnergy f'.cauchy g.cauchy
    hf hg _ _ (actualEnergySequenceRP_spec n hn f g) (actualEnergySequenceRP_spec n hn f' g')

theorem actualEnergySequenceBall_congr (n:ℕ) (hn:0<n) (δ:ℝ) (f g:ActualEnergySequence n)
    (he:actualEnergyEquivalent n f.coeff g.coeff):
    actualEnergyEquivalent n (actualEnergySequenceBall n hn δ f).coeff (actualEnergySequenceBall n hn δ g).coeff:=
  actualBall_energyEquivalent n hn δ f.coeff g.coeff f.l2 g.l2 he

theorem actualEnergySequenceLowRP (n:ℕ) (hn:0<n) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi)
    (f g:ActualEnergySequence n):
    ENNReal.ofReal ((‖actualEnergySequenceRP n hn (actualEnergySequenceBall n hn δ f) g‖+
      ‖actualEnergySequenceRP n hn f (actualEnergySequenceBall n hn δ g)‖)^2)≤
      4*(24+9*(4608:ℝ≥0∞)^2)*ENNReal.ofReal (2*(δ/Real.pi))*(n:ℝ≥0∞)^3*
        actualEnergySequenceValue n g*actualEnergySequenceValue n f:=by
  obtain ⟨E,F,a,b,hE,hF,hElim,hFlim,ha,hb,h⟩:=actualCompletedLowRP n hn δ hd0 hd f.coeff g.coeff f.l2 g.l2 f.homogeneous g.homogeneous f.finiteEnergy g.finiteEnergy f.cauchy g.cauchy
  have he:=tendsto_nhds_unique hElim (actualEnergySequenceValue_spec n f).2
  have hf:=tendsto_nhds_unique hFlim (actualEnergySequenceValue_spec n g).2
  have hA:=tendsto_nhds_unique ha (actualEnergySequenceRP_spec n hn (actualEnergySequenceBall n hn δ f) g)
  have hB:=tendsto_nhds_unique hb (actualEnergySequenceRP_spec n hn f (actualEnergySequenceBall n hn δ g))
  rwa [he,hf,hA,hB] at h

theorem actualEnergySequenceUnrestrictedRP (n:ℕ) (hn:0<n) (f g:ActualEnergySequence n):
    ENNReal.ofReal (‖actualEnergySequenceRP n hn f g‖^2)≤
      (24+9*(4608:ℝ≥0∞)^2)*(n:ℝ≥0∞)^2*actualEnergySequenceValue n g*actualEnergySequenceValue n f:=by
  let C:ℝ≥0∞:=(24+9*(4608:ℝ≥0∞)^2)*(n:ℝ≥0∞)^2
  have hC:C≠⊤:=by unfold C;finiteness
  obtain ⟨hE,hElim⟩:=actualEnergySequenceValue_spec n f
  obtain ⟨hF,hFlim⟩:=actualEnergySequenceValue_spec n g
  have h₁:Tendsto (fun k=>ENNReal.ofReal (‖actualRPFormL2 (f.coeff k) (g.coeff k)‖^2)) atTop
      (𝓝 (ENNReal.ofReal (‖actualEnergySequenceRP n hn f g‖^2))):=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((actualEnergySequenceRP_spec n hn f g).norm.pow 2)
  have h₂:Tendsto (fun k=>C*complexExchangeEnergy n (g.coeff k)*complexExchangeEnergy n (f.coeff k)) atTop
      (𝓝 (C*actualEnergySequenceValue n g*actualEnergySequenceValue n f)):=by
    have hh:=ENNReal.Tendsto.mul (ma:=fun _:ℕ=>C) tendsto_const_nhds (Or.inr hF) hFlim (Or.inr hC)
    exact ENNReal.Tendsto.mul hh (Or.inr hE) hElim (Or.inr (ENNReal.mul_ne_top hC hF))
  exact le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall (fun k=>actualUnrestrictedRPBothL2 n hn (f.coeff k) (g.coeff k) (f.l2 k) (g.l2 k) (f.homogeneous k) (g.homogeneous k)))

#print axioms actualEnergySequenceRP_congr
#print axioms actualEnergySequenceBall_congr
#print axioms actualEnergySequenceLowRP
#print axioms actualEnergySequenceUnrestrictedRP
end
end ASEPTwoPin
