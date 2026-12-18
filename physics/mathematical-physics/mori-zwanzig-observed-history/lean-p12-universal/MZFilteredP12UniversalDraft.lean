import MZFilteredActualHistoryUniqueDraft

open MeasureTheory Set Filter Matrix
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

theorem locallyIntegrable_continuous_primitive {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [CompleteSpace A] (f : ℝ → A) (h : LocallyIntegrable f volume) :
    Continuous (primitive f) :=
  intervalIntegral.continuous_primitive
    (fun _ _ => intervalIntegrable_iff.mpr ((h.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)) 0

theorem actual_graph_history_graph_norm_continuous
    (J : E →ₗᵢ[ℂ] H) (ρ : ℝ) (q : ℝ → H) (r f : ℝ → E)
    (hq : Continuous q) (hr : LocallyIntegrable r volume) (hf : LocallyIntegrable f volume) :
    Continuous (fun t => (primitive (fun s => q s+J (r s)) t,
      q t+J ((ρ:ℂ) • primitive r t-primitive f t))) := by
  let j := J.toContinuousLinearMap
  have hj : LocallyIntegrable (fun s => j (r s)) volume :=
    locallyIntegrable_iff.mpr (fun K hK=>j.integrable_comp (hr.integrableOn_isCompact hK))
  exact (locallyIntegrable_continuous_primitive _ (hq.locallyIntegrable.add hj)).prodMk
    (hq.add (j.continuous.comp
      (((locallyIntegrable_continuous_primitive r hr).const_smul (ρ:ℂ)).sub
        (locallyIntegrable_continuous_primitive f hf))))

theorem halfLineWeightedNorm_congr_ae (a : ℝ) {r r' : ℝ → E}
    (h : ∀ᵐ t : ℝ ∂volume, 0<t → r t=r' t) :
    halfLineWeightedNorm a r=halfLineWeightedNorm a r' := by
  unfold halfLineWeightedNorm
  congr 1
  apply integral_congr_ae
  filter_upwards [h.filter_mono (ae_mono Measure.restrict_le_self),ae_restrict_mem measurableSet_Ioi] with t ht hpos
  rw [ht hpos]

set_option maxHeartbeats 1200000 in
theorem P12_any_original_zero_initial_graph_histories
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (V : ℝ → H' →L[ℂ] H') (K : E →ₗᵢ[ℂ] H')
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hV : ∀ v, ContinuousOn (fun s => V s v) (Ici 0))
    (hUc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (hVc : ∀ s≥0,∀ v, ‖V s v‖≤‖v‖)
    (hUs : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (hVs : ∀ t≥0,∀ s≥0,∀ v,V t (V s v)=V (t+s) v)
    (hU0 : ∀ v,U 0 v=v) (hV0 : ∀ v,V 0 v=v)
    (ε a ρ s : ℝ) (hε : 0≤ε) (ha : 0<a) (hρ : 0<ρ) (hs : 0<s) (hs' : s≤2)
    (hall : ∀ t≥0, ‖actualC V K t-actualC U J t‖≤ε)
    (f W : L2) (hf : Causal f)
    (hw : ∀ᵐ ξ : ℝ ∂volume, W ξ = hzWeight s ξ • (MZVectorLine.FourierL2 f) ξ)
    (r₀ r₁ : ℝ → E) (q₀ : ℝ → H) (q₁ : ℝ → H')
    (hr₀ : LocallyIntegrable r₀ volume) (hr₁ : LocallyIntegrable r₁ volume)
    (h₀ : ZeroInitialGraphHistory U J ρ (unweight a f) r₀ q₀)
    (h₁ : ZeroInitialGraphHistory V K ρ (unweight a f) r₁ q₁) :
    halfLineWeightedNorm a (fun t => r₁ t-r₀ t) ≤ p12Coefficient a ρ ε s * ‖W‖ := by
  obtain ⟨p₀,p₁,x₀,x₁,hp₀,hp₁,hx₀,hx₁,hN⟩ :=
    P12_actual_graph_history_sobolev_stability U J V K hU hV hUc hVc hUs hVs hU0 hV0
      ε a ρ s hε ha hρ hs hs' hall f W hf hw
  have hr0eq := (actual_zero_initial_graph_history_unique U J hUc hU0 ρ hρ (unweight a f)
    r₀ (unweight a p₀) q₀ x₀ hr₀ (unweight_lp_locally_integrable a p₀) h₀ hx₀).2
  have hr1eq := (actual_zero_initial_graph_history_unique V K hVc hV0 ρ hρ (unweight a f)
    r₁ (unweight a p₁) q₁ x₁ hr₁ (unweight_lp_locally_integrable a p₁) h₁ hx₁).2
  apply Eq.trans_le (halfLineWeightedNorm_congr_ae a ?_) hN
  filter_upwards [hr0eq,hr1eq] with t h0 h1 ht
  rw [h0 ht,h1 ht]

#print axioms actual_graph_history_graph_norm_continuous
#print axioms P12_any_original_zero_initial_graph_histories
end MZResidue
