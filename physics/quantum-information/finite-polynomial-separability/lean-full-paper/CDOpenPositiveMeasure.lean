import CDOpenAllNegative
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

namespace ChenDokovic
open Filter Set MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise BigOperators Topology ComplexOrder
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P] {X : P→Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]

def chartCDPromise (Q₀ : QMat24 X) (x : ChartVec24 X) : Prop :=
  (densityChartPoint24 Q₀ x).PosDef ∧
  (∀ S,(multiPartialTranspose24 S (densityChartPoint24 Q₀ x)).PosDef) ∧
  (3≤Fintype.card (CDBipartite.Active X) → ∀ S,x∈interior (chartGroupedOpen24 Q₀ S))

theorem chartSepInterior_promise (Q₀ : QMat24 X) (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1)
    (x : ChartVec24 X) (hx : x∈interior (chartSeparableOpen24 Q₀)) :
    chartCDPromise Q₀ x := by
  have hCut (S : Finset P) : x∈interior (chartGroupedOpen24 Q₀ S) :=
    interior_mono (chartSep_subset_groupedOpen24 S) hx
  have hP (S : Finset P) : (multiPartialTranspose24 S (densityChartPoint24 Q₀ x)).PosDef :=
    chartGroupedInterior_strictOpen24 hH ht S (hCut S)
  refine ⟨?_,hP,fun _=>hCut⟩
  simpa only [multiPT_empty_actual] using hP ∅

theorem CD_no_ae_finite_conjunction {Q₀ π : QMat24 X}
    (h₀ : Q₀∈normalizedProductRays24 X) (hπ : π∈normalizedProductRays24 X)
    (hBad : ¬ CDBipartite.PartIDimensionCriterion X)
    {U : Set (ChartVec24 X)} (hU : IsOpen U)
    (hUπ : ∀ (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1),
      densityChartCoordinates24 Q₀ hH ht π∈U)
    {K : Type*} [Fintype K] (p : K→MvPolynomial (DensityChartIdx24 X) ℝ) :
    0 < volume {x : ChartVec24 X | x∈U ∧ chartCDPromise Q₀ x ∧
      ¬ (x∈chartSeparableOpen24 Q₀ ↔ ∀ j,0≤MvPolynomial.eval x (p j))} := by
  classical
  have hH := normalizedProductRays_herm24 h₀
  have ht : realTrace24 Q₀=1 := h₀.choose_spec.choose_spec.2.2.2
  by_cases hT : ∀ x∈U∩interior (chartSeparableOpen24 Q₀),∀ j,0≤MvPolynomial.eval x (p j)
  · obtain ⟨z,e,he,hB,hOut⟩ := CD_open_all_negative h₀ hπ hBad hU hUπ p hT
    apply (Metric.isOpen_ball.measure_pos volume ⟨z,Metric.mem_ball_self he⟩).trans_le
    apply measure_mono
    intro x hx
    have h := hOut x hx
    refine ⟨hB hx,⟨h.1,h.2.2.2.1,h.2.2.2.2⟩,?_⟩
    intro H
    apply h.2.1
    apply H.mpr
    intro j
    by_cases hp : ∃ y,MvPolynomial.eval y (p j)≠0
    · exact (h.2.2.1 j hp).le
    · push_neg at hp; simp [hp]
  · push_neg at hT
    obtain ⟨z,hz,j,hneg⟩ := hT
    let O := U∩interior (chartSeparableOpen24 Q₀)∩{x | MvPolynomial.eval x (p j)<0}
    have hO : IsOpen O := (hU.inter isOpen_interior).inter
      (isOpen_lt (continuous_qPolynomial24 (p j)) continuous_const)
    have hOne : O.Nonempty := ⟨z,⟨hz,hneg⟩⟩
    apply (hO.measure_pos volume hOne).trans_le
    apply measure_mono
    intro x hx
    refine ⟨hx.1.1,chartSepInterior_promise Q₀ hH ht x hx.1.2,?_⟩
    intro H
    exact not_lt_of_ge ((H.mp (interior_subset hx.1.2)) j) hx.2

#print axioms CD_no_ae_finite_conjunction
end
end ChenDokovic
