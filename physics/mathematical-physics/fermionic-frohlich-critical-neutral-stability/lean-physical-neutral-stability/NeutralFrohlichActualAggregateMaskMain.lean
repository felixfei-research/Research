import NeutralFrohlichActualAggregateMaskHardy

/-! Actual shifted physical short-frame bound and the true all-spin
Hardy estimate from R10's aggregate profiles. No normalized cutoff,
cap, or one-center Hardy hypothesis remains in the main inequality.
The physical N-body fibre marginal identities, aggregate normalized
spin LT, short-frame realization, domain and exact CCR cancellation
are explicit inputs. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal NNReal
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT
variable {Ω A ι E F β : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Fintype β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Main neutral form bound with actual aggregate smooth conditional
profiles, including masks with zero or one anchor. -/
theorem actual_neutral_main_from_short_frames_and_aggregate_masks
    (ν : Measure PhysSpace) (μ : Measure Ω) (x : Ω → ι → PhysSpace)
    (c0 α Ch Cr Cs C K : ℝ) (q : ℕ)
    (hc0 : 0 < c0) (hα : 0 < α) (hCh : 0 ≤ Ch) (hCr : 0 ≤ Cr) (hCs : 0 ≤ Cs)
    (hC1 : 16*Ch ≤ C) (hC2 : 4*Cr+Cs ≤ C) (hcap0 : C*c0 ≤ 1/4)
    (hK : 0 < K) (hq : 0 < q)
    (G : ∀ X, ActualShortFieldFrame (E := E) ν (x X) c0 α Ch Cr)
    (hColl : ∀ᵐ X ∂μ, Function.Injective (x X))
    (hm : Measurable (stateDensity (fun X => (G X).ψ)))
    (hMass : Integrable (fun X => ‖(G X).ψ‖^2) μ)
    (hNorm : (∫ X, ‖(G X).ψ‖^2 ∂μ) = 1)
    (hTi : ∀ i, Integrable (fun X => ∑ l, ‖(G X).p i l‖^2) μ)
    (hG : Integrable (fun X => shiftedNumber ν (G X).g) μ)
    (hR : Integrable (fun X => frameRadiusCost (x X) c0 α*‖(G X).ψ‖^2) μ)
    (hIc : Integrable (fun X => commutatorCost ν (√α) (G X).p (G X).h (G X).g (G X).bd) μ)
    (hIr : Integrable (fun X => residualCost ν (√α) (G X).ψ (G X).r (G X).g) μ)
    (D : AggregateMaskFibres (E := F) (A := A) (β := β)
      (stateMeasure μ (fun X => (G X).ψ)) x
      (fun i => ∫ X, ∑ l, ‖(G X).p i l‖^2 ∂μ) K (q:ℝ))
    (H Comm Res scalar : ℝ)
    (hComm : |Comm| ≤ ∫ X, commutatorCost ν (√α) (G X).p (G X).h (G X).g (G X).bd ∂μ)
    (hRes : |Res| ≤ ∫ X, residualCost ν (√α) (G X).ψ (G X).r (G X).g ∂μ)
    (hScalar : |scalar| ≤ Cs*α*(∫ X, frameRadiusCost (x X) c0 α*‖(G X).ψ‖^2 ∂μ))
    (hExact : H = (∫ X, localKinetic (G X).p ∂μ)+
      (∫ X, shiftedNumber ν (G X).g ∂μ)-Comm+Res+scalar) :
    (1/2:ℝ)*(∫ X, localKinetic (G X).p ∂μ)-
      neutralSpinStabilityConstant K 516 physicalCapConstant (1/64) C c0 q*
      (α+α^2)*(Fintype.card ι:ℝ) ≤ H := by
  let P := stateMeasure μ (fun X => (G X).ψ)
  let T : ι → ℝ := fun i => ∫ X, ∑ l, ‖(G X).p i l‖^2 ∂μ
  let k := hardyConstant (conditionalCapConstant K 516*physicalCapConstant) (q:ℝ) (1/64)
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hk : 0 < k := hardyConstant_pos (actual_aggregate_spin_constant_nonneg K hK) hqR.le (by norm_num)
  have hT : Integrable (fun X => localKinetic (G X).p) μ :=
    integrable_finset_sum _ fun i _ => hTi i
  have hTeq : (∫ X, localKinetic (G X).p ∂μ) = ∑ i, T i := by
    simp only [localKinetic,T]
    exact integral_finset_sum _ fun i _ => hTi i
  haveI : IsFiniteMeasure P := stateMeasure_finite μ _ hMass
  have hPnorm : P.real univ = 1 := stateMeasure_real_univ μ _ hMass hNorm
  have hPcoll : ∀ᵐ X ∂P, Function.Injective (x X) :=
    (withDensity_absolutelyContinuous μ _).ae_le hColl
  have hPIR : Integrable (fun X => frameRadiusCost (x X) c0 α) P :=
    stateMeasure_integrable μ _ hm _ hR
  have hR_eq : (∫ X, frameRadiusCost (x X) c0 α ∂P) =
      ∫ X, frameRadiusCost (x X) c0 α*‖(G X).ψ‖^2 ∂μ :=
    stateMeasure_integral μ _ hm _
  have hs := neutral_shifted_bound_from_actual_short_frames ν μ x c0 α Ch Cr Cs C
    hc0 hα hCh hCr hCs hC1 hC2 hcap0 G hColl hMass hNorm hT hG hR hIc hIr
    H Comm Res scalar hComm hRes hScalar hExact
  rw [hTeq, ← hR_eq] at hs
  have hC : 0 ≤ C := by linarith
  have hGnonneg : 0 ≤ ∫ X, shiftedNumber ν (G X).g ∂μ :=
    integral_nonneg fun X => integral_nonneg fun y => sq_nonneg _
  have hHardy := actual_all_spin_hardy_from_aggregate_masks P x T K (q:ℝ) hK hqR D
  change k*(∫ X,totalPenalty (reciprocalSquareWeights (x X)) ∂P) ≤ ∑ i,T i at hHardy
  rw [integrated_totalPenalty_eq_reciprocal_nearest P x hPcoll] at hHardy
  have hEq : (fun X => totalPenalty (reciprocalSquareWeights (x X))) =ᵐ[P]
      (fun X => ∑ i,(nearestSeparation (x X) i)⁻¹^2) := by
    filter_upwards [hPcoll] with X hX
    exact Finset.sum_congr rfl fun i _ => real_fullPenalty_eq_actual_nearest (x X) hX i
  have hd : ∀ᵐ X ∂P,∀ i,0<nearestSeparation (x X) i := by
    filter_upwards [hPcoll] with X hX
    exact nearestSeparation_pos (x X) hX
  rw [hTeq]
  exact neutral_shifted_form_stability_of_nearest_hardy P
    (fun X i => nearestSeparation (x X) i) α C c0 k H (∑ i,T i)
    (∫ X,shiftedNumber ν (G X).g ∂μ) hPnorm hα hC hc0 hk hGnonneg hd
    hPIR (D.hFull.congr hEq) hHardy hs
end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_neutral_main_from_short_frames_and_aggregate_masks

