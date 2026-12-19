import GinibreEdgeWeakApprox
import GinibreEdgeWeakTightLaws

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 5000000

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] [BorelSpace X]

lemma stripWeak_integral_error
    (μ : ProbabilityMeasure (SWS (X:=X))) (K : Set (SWS (X:=X))) (hK : MeasurableSet K)
    (F : BoundedContinuousFunction (SWS (X:=X)) ℝ)
    (g : C(SWS (X:=X),ℝ)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hKδ : ∀ x ∈ K, ‖g x-F x‖ ≤ δ) (hb : ∀ x, ‖g x‖ ≤ ‖F‖+δ) :
    dist (∫ x, g x ∂(μ : Measure (SWS (X:=X)))) (∫ x,F x ∂(μ : Measure (SWS (X:=X)))) ≤
      δ + (2*‖F‖+δ)*(μ : Measure (SWS (X:=X))).real Kᶜ := by
  let m := (μ : Measure (SWS (X:=X)))
  have hg : Integrable g m := Integrable.of_bound g.continuous.measurable.aestronglyMeasurable _
    (Eventually.of_forall hb)
  have hF : Integrable F m := F.integrable _
  rw [dist_eq_norm,← integral_sub hg hF]
  have hd : Integrable (fun x => g x - F x) m := hg.sub hF
  rw [← integral_add_compl hK hd]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_integral_le_of_norm_le_const (μ := m.restrict K)
    ((ae_restrict_mem hK).mono (fun x hx => hKδ x hx))
  have h2 := norm_integral_le_of_norm_le_const (μ := m.restrict Kᶜ)
    (f := fun x => g x-F x) (C := 2*‖F‖+δ) (Eventually.of_forall (fun x =>
      (norm_sub_le _ _).trans (by linarith [hb x,F.norm_coe_le_norm x])))
  simp only [Measure.real,Measure.restrict_apply_univ] at h1 h2
  change ‖∫ x in K, g x-F x ∂m‖ + ‖∫ x in Kᶜ, g x-F x ∂m‖ ≤ _
  exact add_le_add (h1.trans (mul_le_of_le_one_right hδ measureReal_le_one)) h2

theorem stripWeak_tendsto_of_compact_and_probes {I : Type*} {l : Filter I}
    (μ : I → ProbabilityMeasure (SWS (X:=X))) (ν : ProbabilityMeasure (SWS (X:=X)))
    (hp : ∀ f : BoundedContinuousFunction X NNReal,
      Tendsto (fun i => ∫ x, stripWeakProbe f x ∂(μ i : Measure (SWS (X:=X)))) l
        (𝓝 (∫ x, stripWeakProbe f x ∂(ν : Measure (SWS (X:=X))))))
    (ht : ∀ ε > (0:ℝ), ∃ K : Set (SWS (X:=X)), IsCompact K ∧
      (ν : Measure (SWS (X:=X))).real Kᶜ < ε ∧
      ∀ᶠ i in l, (μ i : Measure (SWS (X:=X))).real Kᶜ < ε) :
    Tendsto μ l (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/8
  let A := 2*‖F‖+δ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨K,hK,hν,hμ⟩ := ht (δ/A) (div_pos hδ hA)
  obtain ⟨g,hga,hgK,hg⟩ := stripWeakAlgebra_compact_approx μ ν hp K hK F δ hδ
  obtain ⟨_,hT⟩ := stripWeakAlgebra_bounded_and_convergent μ ν hp hga
  have hv0 := stripWeak_integral_error ν K hK.isClosed.measurableSet F g δ hδ.le
    (fun x hx => (hgK x hx).le) hg
  have hv1 : A*((ν : Measure (SWS (X:=X))).real Kᶜ) < δ := by
    exact (mul_comm _ _).trans_lt ((lt_div_iff₀ hA).mp hν)
  filter_upwards [hμ,Metric.tendsto_nhds.mp hT δ hδ] with i hi hmid
  have hi0 := stripWeak_integral_error (μ i) K hK.isClosed.measurableSet F g δ hδ.le
    (fun x hx => (hgK x hx).le) hg
  have hi1 : A*((μ i : Measure (SWS (X:=X))).real Kᶜ) < δ := by
    exact (mul_comm _ _).trans_lt ((lt_div_iff₀ hA).mp hi)
  let fμ := ∫ x, F x ∂(μ i : Measure (SWS (X:=X)))
  let gμ := ∫ x, g x ∂(μ i : Measure (SWS (X:=X)))
  let fν := ∫ x, F x ∂(ν : Measure (SWS (X:=X)))
  let gν := ∫ x, g x ∂(ν : Measure (SWS (X:=X)))
  change dist fμ fν < ε
  change dist gμ fμ ≤ δ + A * _ at hi0
  change dist gν fν ≤ δ + A * _ at hv0
  change dist gμ gν < δ at hmid
  have hi2 : dist fμ gμ < 2*δ := by rw [dist_comm]; linarith
  have hv2 : dist gν fν < 2*δ := by linarith
  have h1 := dist_triangle fμ gμ fν
  have h2 := dist_triangle gμ gν fν
  linarith [show δ = ε/8 from rfl]

theorem edgeActual_ginibre_marked_Airy_strip_weak
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (P : BulkEnd) (Ai F₂ : ℝ → ℝ) (H : EdgeHermiteInput P (edgeAiryReference Ai))
    (hc : EdgeCriticalDenseness P) (D : EdgeUnmarkedAiryStripData ν (edgeAiryReference Ai) F₂)
    (a s : ℝ) (ha : Real.sqrt 2 ≤ a) (HT : ∀ v, EdgeHermiteStripInput v) :
    Tendsto (fun n => edgeActualStripWeakLaw n a s) atTop
      (𝓝 (edgeAiryStripWeakLaw D a s ((Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).trans_le ha))) :=
  stripWeak_tendsto_of_compact_and_probes _ _
    (edgeActual_weakLaw_probe_tendsto ν P Ai F₂ H hc D a s ha HT)
    (edgeActual_weakLaws_common_compact ν P Ai F₂ H hc D a s ha HT)

#print axioms edgeActual_ginibre_marked_Airy_strip_weak
end
end GinibreWall
