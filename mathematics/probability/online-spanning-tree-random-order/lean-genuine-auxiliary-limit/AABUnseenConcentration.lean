import AABUniformStochasticError
import Mathlib.Probability.Moments.SubGaussian

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

variable {E : Type*} [Fintype E]

def unseenIndicator (t : ℝ) (e : E) (u : OfferSample E) : ℝ :=
  if t < (u e).1 then 1 else 0

def unseenCount (t : ℝ) (L : Finset E) (u : OfferSample E) : ℝ :=
  ∑ e ∈ L, unseenIndicator t e u

theorem unseenIndicator_mean (t : ℝ) (e : E) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (∫ u,unseenIndicator t e u ∂genuineMarkedArrival E) = 1-t := by
  let m := genuineMarkedArrival E
  let S : Set (OfferSample E) := (fun u => u e) ⁻¹' unseenOffer t
  have hS : MeasurableSet S := (measurableSet_Ioi.prod MeasurableSet.univ).preimage (measurable_pi_apply e)
  have hF : (fun u => unseenIndicator t e u) = S.indicator (fun _ => 1) := by
    funext u
    by_cases hu : t < (u e).1 <;> simp [unseenIndicator,S,unseenOffer,hu]
  have hp : MeasurePreserving (fun u : OfferSample E => u e) m offerLaw :=
    measurePreserving_eval (fun _ : E => offerLaw) e
  change (∫ u,unseenIndicator t e u ∂m) = _
  rw [hF,integral_indicator hS,integral_const,smul_eq_mul,mul_one,Measure.real,
    Measure.restrict_apply_univ]
  change (m ((fun u : OfferSample E => u e) ⁻¹' unseenOffer t)).toReal = _
  have hs : MeasurableSet (unseenOffer t) := measurableSet_Ioi.prod MeasurableSet.univ
  rw [← Measure.map_apply hp.measurable hs,
    hp.map_eq,offer_unseen_mass ht,ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)]

omit [Fintype E] in theorem unseenIndicator_measurable (t : ℝ) (e : E) : Measurable (unseenIndicator t e) := by
  have he : MeasurableSet {u : OfferSample E | t < (u e).1} :=
    measurableSet_lt measurable_const (measurable_fst.comp (measurable_pi_apply e))
  exact measurable_const.piecewise he measurable_const

theorem unseenIndicator_independent (t : ℝ) :
    iIndepFun (unseenIndicator (E:=E) t) (genuineMarkedArrival E) := by
  exact iIndepFun_pi (fun _ => (measurable_const.piecewise
    (measurableSet_lt measurable_const measurable_fst) measurable_const).aemeasurable)

theorem actual_unseen_count_fixed_time (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (L : Finset E) (δ : ℝ) (hδ : 0 ≤ δ) :
    (genuineMarkedArrival E).real
      {u | δ ≤ |unseenCount t L u - (1-t)*L.card|} ≤
        2*Real.exp (-2*δ^2/L.card) := by
  let m := genuineMarkedArrival E
  let X (e : E) (u : OfferSample E) := unseenIndicator t e u - (1-t)
  let c : ℝ≥0 := 1/4
  have hX : iIndepFun X m :=
    (unseenIndicator_independent (E:=E) t).comp (fun (_ : E) (w : ℝ) => w-(1-t))
      (fun _ => measurable_id.sub_const _)
  have hY : iIndepFun (fun e u => -X e u) m :=
    hX.comp (fun (_ : E) (w : ℝ) => -w) (fun _ => measurable_id.neg)
  have he (e : E) : HasSubgaussianMGF (X e) c m := by
    have hB : ∀ᵐ u ∂m, unseenIndicator t e u ∈ Set.Icc (0:ℝ) 1 := by
      apply ae_of_all
      intro u
      unfold unseenIndicator
      split <;> norm_num
    have hh := hasSubgaussianMGF_of_mem_Icc (unseenIndicator_measurable t e).aemeasurable hB
    rw [unseenIndicator_mean t e ht ht1] at hh
    convert hh using 1 <;> norm_num [c]
  have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hX
    (s:=L) (c:=fun _ => c) (fun e _ => he e) hδ
  have h2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY
    (s:=L) (c:=fun _ => c) (fun e _ => (he e).neg) hδ
  have hs (u : OfferSample E) :
      (∑ e ∈ L,X e u) = unseenCount t L u - (1-t)*L.card := by
    simp [X,unseenCount,Finset.sum_sub_distrib,mul_comm] <;> ring
  have hT : {u | δ ≤ |unseenCount t L u - (1-t)*L.card|} =
      {u | δ ≤ ∑ e ∈ L,X e u} ∪ {u | δ ≤ ∑ e ∈ L,-X e u} := by
    ext u
    simp only [Set.mem_union,mem_setOf_eq,Finset.sum_neg_distrib,hs]
    exact le_abs
  have hc : (2:ℝ) * ∑ i ∈ L, (c:ℝ) = L.card/2 := by simp [c]; ring
  push_cast at h1 h2
  rw [hc] at h1 h2
  have hexp : -δ^2 / ((L.card:ℝ)/2) = -2*δ^2/L.card := by ring
  rw [hexp] at h1 h2
  rw [hT]
  exact (measureReal_union_le _ _).trans (by linarith only [h1,h2])

#print axioms actual_unseen_count_fixed_time
end AABFluid
