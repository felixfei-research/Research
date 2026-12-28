import ASEPActualCompletedRPSector
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualSequenceGradient (n:ℕ) (f:ActualEnergySequence n) (k:ℕ):ActualEdgeLp:=
  actualGradientLp n (f.coeff k) (f.finiteEnergy k)

theorem actualEnergy_equiv_gradient_zero (n:ℕ) (f g:ActualEnergySequence n):
    actualEnergyEquivalent n f.coeff g.coeff ↔
      Tendsto (fun k=>actualSequenceGradient n f k-actualSequenceGradient n g k) atTop (𝓝 0):=by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N,hN⟩:=h (ε/2) (by positivity)
    refine ⟨N,?_⟩
    intro k hk
    rw [dist_zero_right]
    have hh:=hN k hk
    rw [actualGradientEnergyDifference n (f.coeff k) (g.coeff k) (f.finiteEnergy k) (g.finiteEnergy k)] at hh
    have he:‖actualSequenceGradient n f k-actualSequenceGradient n g k‖^2≤(ε/2)^2:=
      (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hh
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp he).trans_lt (by linarith)
  · intro h ε hε
    obtain ⟨N,hN⟩:=h ε hε
    refine ⟨N,?_⟩
    intro k hk
    rw [actualGradientEnergyDifference n (f.coeff k) (g.coeff k) (f.finiteEnergy k) (g.finiteEnergy k)]
    apply ENNReal.ofReal_le_ofReal
    have h:=hN k hk
    rw [dist_zero_right] at h
    exact (sq_le_sq₀ (norm_nonneg _) hε.le).mpr h.le

def actualEnergySetoid (n:ℕ):Setoid (ActualEnergySequence n) where
  r:=fun f g=>actualEnergyEquivalent n f.coeff g.coeff
  iseqv:=by
    constructor
    · intro f
      apply (actualEnergy_equiv_gradient_zero n f f).2
      simp
    · intro f g h
      have hh:actualEnergyEquivalent n f.coeff g.coeff:=h
      apply (actualEnergy_equiv_gradient_zero n g f).2
      have H:=((actualEnergy_equiv_gradient_zero n f g).1 hh).neg
      simpa only [neg_sub,neg_zero] using H
    · intro f g u h h'
      have hh:actualEnergyEquivalent n f.coeff g.coeff:=h
      have hh':actualEnergyEquivalent n g.coeff u.coeff:=h'
      apply (actualEnergy_equiv_gradient_zero n f u).2
      have H:=((actualEnergy_equiv_gradient_zero n f g).1 hh).add ((actualEnergy_equiv_gradient_zero n g u).1 hh')
      simpa only [sub_add_sub_cancel,add_zero] using H

theorem actualSequenceGradient_limit (n:ℕ) (f:ActualEnergySequence n):
    ∃ v:ActualEdgeLp,Tendsto (actualSequenceGradient n f) atTop (𝓝 v):=by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩:=f.cauchy (ε/2) (by positivity)
  refine ⟨N,?_⟩
  intro i hi j hj
  have hh:=hN i hi j hj
  rw [actualGradientEnergyDifference n (f.coeff i) (f.coeff j) (f.finiteEnergy i) (f.finiteEnergy j)] at hh
  have he:‖actualSequenceGradient n f i-actualSequenceGradient n f j‖^2≤(ε/2)^2:=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hh
  rw [dist_eq_norm]
  exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp he).trans_lt (by linarith)

theorem actualEnergySequenceValue_congr (n:ℕ) (f g:ActualEnergySequence n)
    (h:actualEnergyEquivalent n f.coeff g.coeff):
    actualEnergySequenceValue n f=actualEnergySequenceValue n g:=by
  obtain ⟨u,hu⟩:=actualSequenceGradient_limit n f
  obtain ⟨v,hv⟩:=actualSequenceGradient_limit n g
  have he:u-v=0:=tendsto_nhds_unique (hu.sub hv) ((actualEnergy_equiv_gradient_zero n f g).1 h)
  have huv:u=v:=sub_eq_zero.mp he
  have hF:Tendsto (fun k=>ENNReal.ofReal (‖actualSequenceGradient n f k‖^2)) atTop (𝓝 (ENNReal.ofReal (‖u‖^2))):=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hu.norm.pow 2)
  have hG:Tendsto (fun k=>ENNReal.ofReal (‖actualSequenceGradient n g k‖^2)) atTop (𝓝 (ENNReal.ofReal (‖v‖^2))):=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hv.norm.pow 2)
  have hFe:Tendsto (fun k=>complexExchangeEnergy n (f.coeff k)) atTop (𝓝 (ENNReal.ofReal (‖u‖^2))):=by
    apply hF.congr'
    exact Eventually.of_forall (fun k=>(actualEnergy_ofGradientLp n (f.coeff k) (actualSequenceGradient n f k) (fun _=>rfl)).symm)
  have hGe:Tendsto (fun k=>complexExchangeEnergy n (g.coeff k)) atTop (𝓝 (ENNReal.ofReal (‖v‖^2))):=by
    apply hG.congr'
    exact Eventually.of_forall (fun k=>(actualEnergy_ofGradientLp n (g.coeff k) (actualSequenceGradient n g k) (fun _=>rfl)).symm)
  rw [tendsto_nhds_unique (actualEnergySequenceValue_spec n f).2 hFe,
    tendsto_nhds_unique (actualEnergySequenceValue_spec n g).2 hGe,huv]

abbrev ActualEnergyCompletion (n:ℕ):=Quotient (actualEnergySetoid n)

def actualCompletedEnergy (n:ℕ) (f:ActualEnergyCompletion n):ℝ≥0∞:=
  Quotient.liftOn f (actualEnergySequenceValue n) (actualEnergySequenceValue_congr n)

def actualCompletedBall (n:ℕ) (hn:0<n) (δ:ℝ):ActualEnergyCompletion n→ActualEnergyCompletion n:=
  Quotient.map (actualEnergySequenceBall n hn δ) (fun _ _ h=>actualEnergySequenceBall_congr n hn δ _ _ h)

def actualCompletedSkewRP (n:ℕ) (hn:0<n) (f g:ActualEnergyCompletion n):ℂ:=
  Quotient.liftOn₂ f g (actualEnergySequenceRP n hn) (fun a b a' b' h h'=>actualEnergySequenceRP_congr n hn a a' b b' h h')

theorem actualCompletedSkewRP_unrestricted (n:ℕ) (hn:0<n) (f g:ActualEnergyCompletion n):
    ENNReal.ofReal (‖actualCompletedSkewRP n hn f g‖^2)≤
      (24+9*(4608:ℝ≥0∞)^2)*(n:ℝ≥0∞)^2*actualCompletedEnergy n g*actualCompletedEnergy n f:=by
  induction f,g using Quotient.inductionOn₂ with
  | _ f g => exact actualEnergySequenceUnrestrictedRP n hn f g

theorem actualCompletedSkewRP_low (n:ℕ) (hn:0<n) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi)
    (f g:ActualEnergyCompletion n):
    ENNReal.ofReal ((‖actualCompletedSkewRP n hn (actualCompletedBall n hn δ f) g‖+
      ‖actualCompletedSkewRP n hn f (actualCompletedBall n hn δ g)‖)^2)≤
      4*(24+9*(4608:ℝ≥0∞)^2)*ENNReal.ofReal (2*(δ/Real.pi))*(n:ℝ≥0∞)^3*
        actualCompletedEnergy n g*actualCompletedEnergy n f:=by
  induction f,g using Quotient.inductionOn₂ with
  | _ f g => exact actualEnergySequenceLowRP n hn δ hd0 hd f g

#print axioms actualEnergySetoid
#print axioms actualEnergySequenceValue_congr
#print axioms actualCompletedSkewRP_unrestricted
#print axioms actualCompletedSkewRP_low
end
end ASEPTwoPin
