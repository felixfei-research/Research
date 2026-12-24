import LiebActualSmoothSlackJetWeightedIdentity

/-! Exact data for the literal and smooth slack values and weighted
Cartesian jets, with no arbitrary additional coefficient premises. -/
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

theorem actual_unregularized_slack_value_data (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1)
    (r t : ActualPhysicalRootApprox d) (hr : ∀ x,0≤r.f x) (ht : ∀ x,0≤t.f x)
    (b : Fin 2) :
    Measurable (actualUnregularizedSlackValue δ r t b) ∧
      ∀ x,0≤actualUnregularizedSlackValue δ r t b x ∧ actualUnregularizedSlackValue δ r t b x≤1 := by
  constructor
  · by_cases hb:b=0
    · have h : actualUnregularizedSlackValue δ r t b=(fun x=>slackTheta δ (r.f x) (t.f x)) := by funext x; simp [actualUnregularizedSlackValue,hb]
      rw [h]; exact actual_slack_theta_measurable δ r.f t.f r.fMeasure t.fMeasure
    · have h : actualUnregularizedSlackValue δ r t b=(fun x=>slackH δ (r.f x) (t.f x)) := by funext x; simp [actualUnregularizedSlackValue,hb]
      rw [h]; exact actual_slack_h_measurable δ r.f t.f r.fMeasure t.fMeasure
  · intro x
    have h := actual_slack_partition_bounds δ (r.f x) (t.f x) hδ.le hδ1 (hr x) (ht x)
    unfold actualUnregularizedSlackValue
    split
    · exact ⟨h.1,h.2.1⟩
    · exact ⟨h.2.2.1,h.2.2.2.1⟩

theorem actual_unregularized_slack_jet_data (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1)
    (r t : ActualPhysicalRootApprox d) (hr : ∀ x,0≤r.f x) (ht : ∀ x,0≤t.f x)
    (b : Fin 2) (j:J) :
    Measurable (actualUnregularizedWeightedJet δ r t b j) ∧
    MemLp (actualUnregularizedWeightedJet δ r t b j) 2 ∧
    (∀ᵐ x ∂volume,r.f x=0→actualUnregularizedWeightedJet δ r t b j x=0) := by
  have h := actual_weighted_slack_jet_data δ r t hδ hδ1 hr ht j
  by_cases hb:b=0
  · have he : actualUnregularizedWeightedJet δ r t b j=actualWeightedThetaJet δ r t j := by funext x; simp [actualUnregularizedWeightedJet,hb]
    rw [he]; exact ⟨h.1,h.2.1,h.2.2.2.2.mono fun _ hx hz=>(hx hz).1⟩
  · have he : actualUnregularizedWeightedJet δ r t b j=actualWeightedHJet δ r t j := by funext x; simp [actualUnregularizedWeightedJet,hb]
    rw [he]; exact ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.mono fun _ hx hz=>(hx hz).2⟩

theorem actual_smooth_slack_value_data (δ ε κ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (hε : 0<ε) (hκ : 0<κ)
    (r t : ActualPhysicalRootApprox d) (b:Fin 2) :
    Measurable (actualSmoothSlackValue δ ε κ r t b) ∧
      ∀ x,0≤actualSmoothSlackValue δ ε κ r t b x ∧ actualSmoothSlackValue δ ε κ r t b x≤1 := by
  have hc := actual_smooth_theta_h_continuous δ ε κ hδ hδ1 hε hκ
  constructor
  · by_cases hb:b=0
    · have h : actualSmoothSlackValue δ ε κ r t b=(fun x=>actualSmoothTheta δ ε κ (r.f x) (t.f x)) := by funext x; simp [actualSmoothSlackValue,actualSmoothSlackFactor,hb]
      rw [h]
      change Measurable ((fun p:ℝ×ℝ=>actualSmoothTheta δ ε κ p.1 p.2) ∘ (fun x:E=>(r.f x,t.f x)))
      exact hc.1.measurable.comp (r.fMeasure.prodMk t.fMeasure)
    · have h : actualSmoothSlackValue δ ε κ r t b=(fun x=>actualSmoothH δ ε κ (r.f x) (t.f x)) := by funext x; simp [actualSmoothSlackValue,actualSmoothSlackFactor,hb]
      rw [h]
      change Measurable ((fun p:ℝ×ℝ=>actualSmoothH δ ε κ p.1 p.2) ∘ (fun x:E=>(r.f x,t.f x)))
      exact hc.2.1.measurable.comp (r.fMeasure.prodMk t.fMeasure)
  · intro x
    have h := actual_smooth_theta_h_bounds δ ε κ (r.f x) (t.f x) hδ hδ1 hε hκ
    unfold actualSmoothSlackValue actualSmoothSlackFactor
    split
    · exact ⟨h.1,h.2.2.1⟩
    · exact ⟨hδ.le.trans h.2.2.2.1,h.2.2.2.2⟩

#print axioms actual_unregularized_slack_value_data
#print axioms actual_unregularized_slack_jet_data
#print axioms actual_smooth_slack_value_data
end LiebFiniteSpinSewing
