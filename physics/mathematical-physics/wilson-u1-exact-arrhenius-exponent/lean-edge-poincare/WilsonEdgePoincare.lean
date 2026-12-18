import WilsonRepresentative
import WilsonEdgeDescent

noncomputable section
namespace WilsonUpper
open MeasureTheory ProbabilityTheory WilsonTorus Topology
open scoped BigOperators ProbabilityTheory

abbrev EDeriv (n : ℕ) := (Edge n → ℝ) →L[ℝ] ℝ

def realRep (n : ℕ) : Rep n →L[ℝ] (QuotientCoordinate n → ℝ) :=
  { toFun := fun x i => x ((coordEquiv n).symm i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := continuous_pi fun i => continuous_apply ((coordEquiv n).symm i) }

def liftRep (n : ℕ) (x : Rep n) : Edge n → ℝ :=
  continuousQuotientLift n (realRep n x)

theorem liftRep_right (n : ℕ) (x : Rep n) :
    edgeQuotient (circleEdges (liftRep n x)) = circleRep n x := by
  rw [circleEdges_commutes]
  change circleCoords (linearEdgeQuotient n (linearQuotientLift n (realRep n x))) = _
  rw [linearQuotientLift_right]
  rfl

theorem continuous_bounded_compact {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] {f : X → ℝ} (hf : Continuous f) :
    BoundedMeasurable f := by
  refine ⟨hf.measurable, ?_⟩
  obtain ⟨C,hC⟩ := (isCompact_range hf.norm).bddAbove
  exact ⟨C,fun x => hC ⟨x,rfl⟩⟩

theorem directional_expand {n : ℕ} (A : EDeriv n) (v : Edge n → ℝ) :
    A v = ∑ j, v j * A (Pi.single j 1) := by
  have H : v = ∑ j : Edge n, v j • (Pi.single j (1:ℝ) : Edge n → ℝ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply, mul_ite]
  conv_lhs => rw [H]
  rw [map_sum]
  simp

theorem realRep_update (n : ℕ) (x : Rep n) (i : Fin (plaqueCount n+2)) (t : ℝ) :
    realRep n (Function.update x i t) = Function.update (realRep n x) (coordEquiv n i) t := by
  funext j
  change Function.update x i t ((coordEquiv n).symm j) =
    Function.update (realRep n x) (coordEquiv n i) t j
  by_cases H : j = coordEquiv n i
  · subst j
    rw [show (coordEquiv n).symm (coordEquiv n i) = i from (coordEquiv n).symm_apply_apply i, Function.update_self,Function.update_self]
  · have K : (coordEquiv n).symm j ≠ i := by
      intro E; apply H; simpa using congrArg (coordEquiv n) E
    simp only [Function.update_of_ne H,Function.update_of_ne K]
    rfl

/-- Actual original compact-edge Wilson Gibbs Poincaré upper bound. The gradient is
the continuous derivative of the actual periodic real-coordinate lift. -/
theorem actual_Wilson_edge_poincare (n : ℕ) (hn : 0 < n) (β : ℝ) (hβ : 0 ≤ β)
    (f : (Edge n → CircleAngle) → ℝ) (hf : Continuous f) (hg : GaugeInvariant f)
    (A : (Edge n → ℝ) → EDeriv n) (hA : Continuous A)
    (hD : ∀ x, HasFDerivAt (edgeFn f) (A x) x) :
    ∃ G : (Edge n → CircleAngle) → EDeriv n, Continuous G ∧
      (∀ x, G (circleEdges x) = A x) ∧
      variance f (actualWilsonEdgeLaw n β) ≤
      (Real.pi^2/2)*Real.exp (2*β) *
        ((Fintype.card (QuotientCoordinate n) * Fintype.card (Edge n) : ℕ):ℝ) *
        ∫ a, (∑ j : Edge n, (G a (Pi.single j 1))^2) ∂actualWilsonEdgeLaw n β := by
  let K := tiltedLaw (circleProduct (QuotientCoordinate n)) (torusQuotientWeight n β)
  let E := actualWilsonEdgeLaw n β
  let R := wilsonQuotientLaw (plaqueCount n) β
  let Q := edgeQuotient (n := n) (A := CircleAngle)
  obtain ⟨F,hF,hFQ⟩ := compact_fiber_descend (edgeQuotient_continuous n)
    (edgeQuotient_surjective hn) hf (fun {_ _} h => actual_edgeGauge_fiber hg h)
  have cq : IsQuotientMap (circleEdges (n := n)) := by
    exact (IsOpenQuotientMap.piMap
      (f := fun (_ : Edge n) (x : ℝ) => (x : CircleAngle))
      (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)).isQuotientMap
  have qQ := (IsQuotientMap.of_surjective_continuous
    (edgeQuotient_surjective (A := CircleAngle) hn) (edgeQuotient_continuous n)).comp cq
  let J := fun q => A (Classical.choose (qQ.surjective q))
  have hJQ (x : Edge n → ℝ) : J (Q (circleEdges x)) = A x :=
    edge_deriv_fiber hg (hD _) (hD _) (Classical.choose_spec (qQ.surjective (Q (circleEdges x))))
  have hJ : Continuous J := qQ.continuous_iff.mpr (by rwa [show J ∘ (Q ∘ circleEdges) = A from funext hJQ])
  refine ⟨J ∘ Q, hJ.comp (edgeQuotient_continuous n), hJQ, ?_⟩
  let D (i : Fin (plaqueCount n+2)) (x : Rep n) :=
    J (circleRep n x) (actualBasisLift n (coordEquiv n i))
  have rep_cont : Continuous (circleRep n) := by
    apply continuous_pi
    intro j
    exact (show Continuous ((↑) : ℝ → CircleAngle) from continuous_quotient_mk').comp
      (continuous_apply _)
  have hL (x : Rep n) : F (circleRep n x) = edgeFn f (liftRep n x) := by
    rw [← liftRep_right, hFQ]; rfl
  have hJL (x : Rep n) : J (circleRep n x) = A (liftRep n x) := by
    rw [← liftRep_right]; exact hJQ _
  have T : CoordinateTests (F ∘ circleRep n) D := by
    refine ⟨(continuous_bounded_compact hF).comp rep_cont.measurable, ?_, ?_, ?_⟩
    · intro i
      exact (continuous_bounded_compact
        (hJ.clm_apply continuous_const : Continuous (fun q => J q (actualBasisLift n (coordEquiv n i))))).comp
          rep_cont.measurable
    · intro i x
      apply ((hJ.comp rep_cont).clm_apply continuous_const).comp
      apply continuous_pi
      intro j
      by_cases hj : j = i
      · subst j; simpa only [Function.update_self] using (continuous_id : Continuous (fun z : ℝ => z))
      · simpa only [Function.update_of_ne hj] using (continuous_const (y := x j) : Continuous (fun _ : ℝ => x j))
    · intro i x t
      let q := realRep n (Function.update x i t)
      have hi : q (coordEquiv n i) = t := by dsimp only [q]; rw [realRep_update,Function.update_self]
      have hd := actual_quotient_directional_chain n (edgeFn f) q (A (continuousQuotientLift n q))
        (hD _) (coordEquiv n i)
      rw [hi] at hd
      have hup (s : ℝ) : realRep n (Function.update x i s) =
          Function.update q (coordEquiv n i) s := by
        dsimp only [q]
        rw [realRep_update, realRep_update, Function.update_idem]
      have eq : (fun s => (F ∘ circleRep n) (Function.update x i s)) =
          fun s => edgeFn f (continuousQuotientLift n (Function.update q (coordEquiv n i) s)) := by
        funext s
        rw [Function.comp_apply,hL,liftRep,hup]
      rw [eq]
      simpa only [D,hJL,liftRep] using hd
  have result := actual_wilson_quotient_poincare (plaqueCount n) β hβ (F ∘ circleRep n) D T
  let B (q : QuotientCoordinate n → CircleAngle) :=
    ∑ i : Fin (plaqueCount n+2), (J q (actualBasisLift n (coordEquiv n i)))^2
  let U (q : QuotientCoordinate n → CircleAngle) := ∑ j : Edge n, (J q (Pi.single j 1))^2
  have hB : Continuous B := by unfold B; fun_prop
  have hU : Continuous U := by unfold U; fun_prop
  have hEq := actual_Wilson_edge_pushforward n hn β
  have hRep := actual_Wilson_representative_pushforward n β hβ
  have V₁ : variance (F ∘ circleRep n) R = variance F K :=
    hRep.variance_fun_comp hF.measurable.aemeasurable
  have V₂ : variance f E = variance F K := by
    rw [← hEq.variance_fun_comp hF.measurable.aemeasurable]
    congr 1
    exact (funext hFQ).symm
  have I₁ : (∫ x, (∑ i, (D i x)^2) ∂R) = ∫ q, B q ∂K :=
    by
      change (∫ x, B (circleRep n x) ∂R) = _
      have M : R.map (circleRep n) = K := hRep.map_eq
      rw [← M]
      exact (integral_map hRep.aemeasurable (M ▸ hB.measurable.aestronglyMeasurable)).symm
  have I₂ : (∫ a, U (Q a) ∂E) = ∫ q, U q ∂K :=
    by
      have M : E.map Q = K := hEq.map_eq
      rw [← M]
      exact (integral_map hEq.aemeasurable (M ▸ hU.measurable.aestronglyMeasurable)).symm
  let c : ℝ := ((Fintype.card (QuotientCoordinate n) * Fintype.card (Edge n) : ℕ):ℝ)
  have hDom (q : QuotientCoordinate n → CircleAngle) : B q ≤ c * U q := by
    unfold B U c
    rw [(coordEquiv n).sum_comp (fun i => ((J q) (actualBasisLift n i))^2)]
    simp_rw [directional_expand (J q) (actualBasisLift n _)]
    exact squaredSum_directional_le (actualBasisLift n) _ (actualBasisLift_bounded n)
  have Kprob : IsProbabilityMeasure K := by
    dsimp [K]
    refine tiltedLaw_isProbability _ _ ?_ (Real.exp (-β*((plaqueCount n : ℝ)+1))) (Real.exp_pos _) ?_
    · apply continuous_bounded_compact
      have H := circleCos_cont
      exact continuous_subtype_val.comp (by unfold torusQuotientWeight; fun_prop)
    · intro q
      rw [torusQuotientWeight,Real.coe_toNNReal _ (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      rw [neg_mul, ← mul_neg]
      apply mul_le_mul_of_nonneg_left _ hβ
      have g (r : CircleAngle) : -1 ≤ circleCos r := by
        obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective r
        rw [circleCos_coe]
        exact Real.neg_one_le_cos x
      rw [neg_add]
      exact add_le_add (by simpa using Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) =>
        g (q (.inl p)))) (g _)
  have HInt := integral_mono ((continuous_bounded_compact hB).integrable K)
    (((continuous_bounded_compact hU).integrable K).const_mul c) hDom
  rw [integral_const_mul] at HInt
  rw [V₁,I₁] at result
  change variance f E ≤ _ * _ * ∫ a, U (Q a) ∂E
  rw [V₂,I₂,mul_assoc]
  exact result.trans (mul_le_mul_of_nonneg_left HInt (by positivity))

#print axioms actual_Wilson_edge_poincare
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

abbrev area (n : ℕ) := (n+1)^2

theorem wilson_edge_coordinate_count_bound (n : ℕ) :
    ((Fintype.card (QuotientCoordinate n) * Fintype.card (Edge n) : ℕ):ℝ) ≤
      6 * (area n : ℝ)^2 := by
  have hp : Fintype.card (independentPlaquette n) ≤ Fintype.card (Vertex n) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hv : Fintype.card (Vertex n) = area n := by simp [area,pow_two]
  have he : Fintype.card (Edge n) = 2*area n := by simp [hv]
  have hq : Fintype.card (QuotientCoordinate n) ≤ 3*area n := by
    rw [hv] at hp
    rw [Fintype.card_sum, Fintype.card_bool] 
    have H : 1 ≤ area n := Nat.one_le_pow _ _ (by omega)
    omega
  rw [he]
  have H := Nat.mul_le_mul_right (2*area n) hq
  have H' : ((Fintype.card (QuotientCoordinate n) * (2*area n) : ℕ):ℝ) ≤
      (((3*area n)*(2*area n):ℕ):ℝ) := by exact_mod_cast H
  push_cast at H' ⊢
  nlinarith

/-- An explicit upper bound with (M=(n+1)^2), stronger than the printed
(O(M^4)e^{2β}) estimate. No claim on the lower bound or Arrhenius equality. -/
theorem actual_Wilson_edge_poincare_area (n : ℕ) (hn : 0 < n) (β : ℝ) (hβ : 0 ≤ β)
    (f : (Edge n → CircleAngle) → ℝ) (hf : Continuous f) (hg : GaugeInvariant f)
    (hs : ContDiff ℝ 1 (edgeFn f)) :
    ∃ G : (Edge n → CircleAngle) → EDeriv n, Continuous G ∧
      (∀ x, G (circleEdges x) = fderiv ℝ (edgeFn f) x) ∧
      variance f (actualWilsonEdgeLaw n β) ≤
      3*Real.pi^2*(area n : ℝ)^2 * Real.exp (2*β) *
        ∫ a, (∑ j : Edge n, (G a (Pi.single j 1))^2) ∂actualWilsonEdgeLaw n β := by
  have hc : Continuous (fderiv ℝ (edgeFn f)) := hs.continuous_fderiv (by norm_num)
  have hh (x : Edge n → ℝ) : HasFDerivAt (edgeFn f) (fderiv ℝ (edgeFn f) x) x :=
    (hs.differentiable (by norm_num) x).hasFDerivAt
  obtain ⟨G,hG,hGe,H⟩ := actual_Wilson_edge_poincare n hn β hβ f hf hg _ hc hh
  refine ⟨G,hG,hGe,H.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun _ =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have J := mul_le_mul_of_nonneg_left (wilson_edge_coordinate_count_bound n)
    (show 0 ≤ Real.pi^2/2*Real.exp (2*β) by positivity)
  convert J using 1
  ring

#print axioms actual_Wilson_edge_poincare_area
end WilsonUpper
end
