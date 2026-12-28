import ASEPActualBallArea
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem actualGradientPointwiseLimit (u:ℕ→ActualEdgeLp) (v:ActualEdgeLp)
    (h:Tendsto u atTop (𝓝 v)) (e:MarkedEdge):
    Tendsto (fun k=>u k e) atTop (𝓝 (v e)):=by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N,hN⟩:=h ε hε
  refine ⟨N,?_⟩
  intro k hk
  have H:=hN k hk
  rw [dist_eq_norm] at H ⊢
  exact (lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞)≠0) (u k-v) e).trans_lt H

theorem actualGradientMarkedMass (n:ℕ) (f:Finset Site→ℂ) (hf:complexExchangeEnergy n f≠⊤)
    (e:MarkedEdge):
    fullMarkedMass n f e=ENNReal.ofReal (‖actualGradientLp n f hf e‖^2):=by
  classical
  change fullMarkedMass n f e=ENNReal.ofReal (‖actualEdgeGradient n f e‖^2)
  unfold fullMarkedMass actualEdgeGradient markedNorm
  split_ifs <;> simp

theorem actualCompletedFixedBondLocalization (n:ℕ) (hn:0<n) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi)
    (f:ActualEnergySequence n) (v:ActualEdgeLp)
    (hv:Tendsto (actualSequenceGradient n (actualEnergySequenceBall n hn δ f)) atTop (𝓝 v))
    (a b:Site):
    (∑' B:Finset Site,ENNReal.ofReal (‖v ((a,b),B)‖^2))≤
      (ENNReal.ofReal (δ/Real.pi))^2*actualEnergySequenceValue n f:=by
  let q:=actualEnergySequenceBall n hn δ f
  let C:ℝ≥0∞:=(ENNReal.ofReal (δ/Real.pi))^2
  have hC:C≠⊤:=by unfold C;finiteness
  obtain ⟨hE,hlim⟩:=actualEnergySequenceValue_spec n f
  have h₂:Tendsto (fun k=>C*complexExchangeEnergy n (f.coeff k)) atTop (𝓝 (C*actualEnergySequenceValue n f)):=
    ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr hE) hlim (Or.inr hC)
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  have h₁:Tendsto (fun k=>∑ B∈S,ENNReal.ofReal (‖actualSequenceGradient n q k ((a,b),B)‖^2)) atTop
      (𝓝 (∑ B∈S,ENNReal.ofReal (‖v ((a,b),B)‖^2))):=by
    apply tendsto_finset_sum
    intro B hB
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((actualGradientPointwiseLimit _ _ hv ((a,b),B)).norm.pow 2)
  apply le_of_tendsto_of_tendsto h₁ h₂
  filter_upwards [] with k
  have hh:∀ B:Finset Site,ENNReal.ofReal (‖actualSequenceGradient n q k ((a,b),B)‖^2)=fullMarkedMass n (q.coeff k) ((a,b),B):=
    fun B=>(actualGradientMarkedMass n (q.coeff k) (q.finiteEnergy k) ((a,b),B)).symm
  simp_rw [hh]
  exact (ENNReal.sum_le_tsum S).trans (actualFixedBondBallRadialLocalization n hn δ hd0 hd (f.coeff k) (f.l2 k) a b)

def actualSequenceGradientValue (n:ℕ) (f:ActualEnergySequence n):ActualEdgeLp:=
  Classical.choose (actualSequenceGradient_limit n f)

theorem actualSequenceGradientValue_spec (n:ℕ) (f:ActualEnergySequence n):
    Tendsto (actualSequenceGradient n f) atTop (𝓝 (actualSequenceGradientValue n f)):=
  Classical.choose_spec (actualSequenceGradient_limit n f)

theorem actualSequenceGradientValue_congr (n:ℕ) (f g:ActualEnergySequence n)
    (h:actualEnergyEquivalent n f.coeff g.coeff):
    actualSequenceGradientValue n f=actualSequenceGradientValue n g:=
  sub_eq_zero.mp (tendsto_nhds_unique ((actualSequenceGradientValue_spec n f).sub (actualSequenceGradientValue_spec n g))
    ((actualEnergy_equiv_gradient_zero n f g).1 h))

def actualCompletedGradient (n:ℕ) (f:ActualEnergyCompletion n):ActualEdgeLp:=
  Quotient.liftOn f (actualSequenceGradientValue n) (actualSequenceGradientValue_congr n)

theorem actualCompletedFixedBondRadial (n:ℕ) (hn:0<n) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi)
    (f:ActualEnergyCompletion n) (a b:Site):
    (∑' B:Finset Site,ENNReal.ofReal (‖actualCompletedGradient n (actualCompletedBall n hn δ f) ((a,b),B)‖^2))≤
      (ENNReal.ofReal (δ/Real.pi))^2*actualCompletedEnergy n f:=by
  induction f using Quotient.inductionOn with
  | _ f => exact actualCompletedFixedBondLocalization n hn δ hd0 hd f _ (actualSequenceGradientValue_spec n (actualEnergySequenceBall n hn δ f)) a b

#print axioms actualCompletedFixedBondLocalization
#print axioms actualCompletedFixedBondRadial
end
end ASEPTwoPin
