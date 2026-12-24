import IwaniecActualFourierContactUniqueness

/-! The actual residual vanishes almost everywhere on the entire
open slack region, not merely in a limiting test pairing. The
Fourier-character test uniqueness removes the density assumption.
The remaining Sobolev locality step is explicitly supplied as the
physical derivative interface. -/
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "μ" => actualTorusHaar d
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [FiniteDimensional ℝ U]

theorem actual_slack_pairings_to_all_slack (R : ℝ) (hR : 0<R)
    (h : H2 μ U) (z : H2 μ E)
    (hPair : ∀ ε,0<ε→ε<R/2→∀ φ : ActualTorusC1Test d U,
      (∫ q,⟪h q,actualSlackCutoff (R-ε) (z q) • φ.value q⟫ ∂μ)=0) :
    ∀ᵐ q ∂μ,‖z q‖<R→h q=0 := by
  let ε (k : ℕ) := R/((k:ℝ)+3)
  have hε₁ (k : ℕ) : 0<ε k := div_pos hR (by positivity)
  have hε₂ (k : ℕ) : ε k<R/2 := by
    unfold ε
    apply (div_lt_div_iff_of_pos_left hR (by positivity) (by positivity)).mpr
    have hk : 0≤(k:ℝ) := Nat.cast_nonneg _
    linarith
  have H : ∀ᵐ q ∂μ,∀ k,‖z q‖<R-ε k→h q=0 :=
    ae_all_iff.mpr (fun k=>actual_cutoff_residual_zero_on_slack (R-ε k) h z (hPair _ (hε₁ k) (hε₂ k)))
  filter_upwards [H] with q hq
  intro hSlack
  obtain ⟨k,hk⟩ := exists_nat_gt (R/(R-‖z q‖))
  have hden : 0<R-‖z q‖ := sub_pos.mpr hSlack
  have hlt : ε k<R-‖z q‖ := by
    unfold ε
    apply (div_lt_iff₀ (by positivity : 0<(k:ℝ)+3)).mpr
    have hh := (div_lt_iff₀ hden).mp hk
    nlinarith only [hh,hden]
  exact hq k (by linarith)

theorem literal_periodic_contact_residual_ae
    (B : d→U→L[ℝ]E) (a : E) (R L : ℝ) (hR : 0<R) (hL : 0≤L)
    (η ζ : H2 μ U) (z : H2 μ E)
    (hη : weakGaugePi μ (actualWeakTestAdjoint (fun j=>(B j).adjoint)) η=η)
    (hζ : weakGaugePi μ (actualWeakTestAdjoint (fun j=>(B j).adjoint)) ζ=ζ)
    (hz : z∈pointRadius μ R)
    (hZ : ∀ φ,⟪actualWeakTestValue φ,z⟫=⟪actualWeakTestValue φ,actualConstantL2 a⟫+
        ⟪actualWeakTestAdjoint (fun j=>(B j).adjoint) φ,ζ⟫)
    (hmin : ‖η-ζ‖=⨅ v : actualPeriodicConstraint (fun j=>(B j).adjoint) a R,‖η-(v:H2 μ U)‖)
    (ts : ℕ→ℝ) (ht : ∀ k,0<ts k) (ht0 : Tendsto ts atTop (𝓝 0))
    (ν : ℕ→Measure (ActualTorus d)) [∀ k,IsProbabilityMeasure (ν k)]
    (heven : ∀ k,MeasurePreserving (fun y : ActualTorus d=>-y) (ν k) (ν k))
    (hSupport : ∀ s : Set (ActualTorus d),s∈𝓝 0→ ∀ᶠ k in atTop,∀ᵐ y ∂(ν k),y∈s)
    (hbound : ∀ k,∀ᵐ y ∂(ν k),‖η-actualTorusShift y η‖≤L*ts k)
    (zs : ℕ→ActualTorusC1Test d E)
    (hRep : ∀ k,torusContinuousL2 (zs k).value=actualPeriodicAverage (ν k) z)
    (hJets : ∀ ε,0<ε→ε<R/2→∀ φ : ActualTorusC1Test d U,
      ∃ c : ℝ,0<c ∧ ∀ k q,‖(c*ts k) • actualExteriorContinuous B (actualSlackTest (R-ε) (zs k) φ) q‖≤ε) :
    ∀ᵐ q ∂μ,‖z q‖<R→(η-ζ) q=0 := by
  apply actual_slack_pairings_to_all_slack R hR (η-ζ) z
  intro ε hε hεR φ
  obtain ⟨c,hc,hcJet⟩ := hJets ε hε hεR φ
  exact literal_periodic_slack_pairing_zero B a R ε c L hR.le (by linarith) hc hL η ζ z hη hζ hz hZ hmin
    ts ht ht0 ν heven hSupport hbound zs hRep φ hcJet

theorem literal_periodic_exterior_contact_of_locality
    (R : ℝ) (h : H2 μ U) (z Dη Dζ : H2 μ E)
    (hSlack : ∀ᵐ q ∂μ,‖z q‖<R→h q=0)
    (hLocality : ∀ᵐ q ∂μ,h q=0→Dη q-Dζ q=0) :
    ∀ᵐ q ∂μ,‖z q‖<R→Dη q=Dζ q := by
  filter_upwards [hSlack,hLocality] with q hs hl
  intro hq
  exact sub_eq_zero.mp (hl (hs hq))

#print axioms IwaniecMartin.actual_slack_pairings_to_all_slack
#print axioms IwaniecMartin.literal_periodic_contact_residual_ae
#print axioms IwaniecMartin.literal_periodic_exterior_contact_of_locality
end IwaniecMartin

