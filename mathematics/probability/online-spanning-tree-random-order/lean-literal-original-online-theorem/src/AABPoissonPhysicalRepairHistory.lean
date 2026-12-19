import AABPoissonUnrestrictedValue
import AABPoissonRepairReplay
import Mathlib.MeasureTheory.Function.Floor
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 2000000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def physicalRepairAcceptWindow (n : ℕ) (η : ℝ) : Set (CheapPhysicalOffer n) :=
  {z | 1-η<z.1 ∧ z.1<1 ∧ z.2.2∈Ioc 0 (4/((n:ℝ)*(1-z.1)))}

theorem physicalRepairAcceptWindow_measurable (n : ℕ) (η : ℝ) :
    MeasurableSet (physicalRepairAcceptWindow n η) := by
  have ht : Measurable (fun z : CheapPhysicalOffer n => z.1) := measurable_fst
  have hx : Measurable (fun z : CheapPhysicalOffer n => z.2.2) :=
    measurable_snd.comp measurable_snd
  have hi : Measurable (fun z : CheapPhysicalOffer n => 4/((n:ℝ)*(1-z.1))) :=
    measurable_const.div (measurable_const.mul (measurable_const.sub ht))
  exact (measurableSet_lt measurable_const ht).inter ((measurableSet_lt ht measurable_const).inter
    ((measurableSet_lt measurable_const hx).inter (measurableSet_le hx hi)))

def repairPastCap (n : ℕ) (t : ℝ) : ℕ := ⌈4/((n:ℝ)*(1-t))⌉₊ + 1

theorem repairPastCap_measurable (n : ℕ) : Measurable (repairPastCap n) :=
  (Nat.measurable_ceil.comp (measurable_const.div (measurable_const.mul
    (measurable_const.sub measurable_id)))).add measurable_const

theorem physicalRepair_pastStripe_lt_cap {n j : ℕ} (hn : 0<n) {η t : ℝ} (ht : t<1)
    {z : CheapPhysicalOffer n} (hs : z.1<t) (hx : 0≤z.2.2)
    (hW : shiftedPoissonOffer j z ∈ physicalRepairAcceptWindow n η) :
    j<repairPastCap n t := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hc : (4:ℝ)/((n:ℝ)*(1-z.1)) ≤ 4/((n:ℝ)*(1-t)) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos hnR (sub_pos.mpr ht))
      (mul_le_mul_of_nonneg_left (by linarith) hnR.le)
  have hq : (j:ℝ) ≤ (4:ℝ)/((n:ℝ)*(1-t)) :=
    (le_add_of_nonneg_right hx).trans (hW.2.2.2.trans hc)
  have hb : j≤⌈4/((n:ℝ)*(1-t))⌉₊ := by
    exact_mod_cast hq.trans (Nat.le_ceil _)
  exact Nat.lt_succ_of_le hb

def physicalRepairHistoryQuery {n : ℕ} (η : ℝ) (j : ℕ)
    (code : CheapPhysicalOffer n→ℕ→Bool) (hcode : Measurable code) (a : FiniteBoolQuery) :
    PoissonHistoryQuery n :=
  ⟨j,⟨(shiftedPoissonOffer j ⁻¹' physicalRepairAcceptWindow n η) ∩
     ((repairPhysicalToLog n η ∘ shiftedPoissonOffer j) ⁻¹' finiteBoolQuerySet code a),
    ((shiftedOffer_measurable j) (physicalRepairAcceptWindow_measurable n η)).inter
      (((clockFirstPhysicalLog_measurable n η).comp (shiftedOffer_measurable j))
        (finiteBoolQuerySet_measurable hcode a))⟩⟩

def physicalRepairCausalCounts {n : ℕ} (η : ℝ)
    (code : CheapPhysicalOffer n→ℕ→Bool) (hcode : Measurable code)
    (t : ℝ) (hist : PoissonHistoryQuery n→ℕ) (a : FiniteBoolQuery) : ℕ :=
  ∑ j ∈ Finset.range (repairPastCap n t), hist (physicalRepairHistoryQuery η j code hcode a)

theorem physicalRepairCausalCounts_joint {n : ℕ} (η : ℝ)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hcode : Measurable code) :
    Measurable (fun p : ℝ × (PoissonHistoryQuery n→ℕ) => physicalRepairCausalCounts η code hcode p.1 p.2) := by
  apply measurable_pi_lambda
  intro a
  exact poisson_measurable_finite_choice (fun p : ℝ × (PoissonHistoryQuery n→ℕ) => repairPastCap n p.1)
    (fun k => (measurableSet_singleton k).preimage ((repairPastCap_measurable n).comp measurable_fst))
    (fun k p => ∑ j ∈ Finset.range k,p.2 (physicalRepairHistoryQuery η j code hcode a))
    (fun k => Finset.measurable_sum _ fun j _ =>
      (measurable_pi_apply (physicalRepairHistoryQuery η j code hcode a)).comp measurable_snd)

theorem physicalRepairCausalCounts_exact {n : ℕ} (η : ℝ) {code : CheapPhysicalOffer n→ℕ→Bool}
    (hcode : Measurable code) (t : ℝ) (p : UnboundedPoissonTape n) (a : FiniteBoolQuery) :
    physicalRepairCausalCounts η code hcode t (poissonStrictPastCounts t p) a =
      ∑ j ∈ Finset.range (repairPastCap n t), poissonTapeCount
        (((shiftedPoissonOffer j ⁻¹' physicalRepairAcceptWindow n η) ∩
         ((repairPhysicalToLog n η ∘ shiftedPoissonOffer j) ⁻¹' finiteBoolQuerySet code a)) ∩
          {z | z.1<t}) (p j) := rfl

local instance {n : ℕ} : MeasurableSpace (SimpleGraph (Fin n)) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def repairLabelReplay {n : ℕ} : SimpleGraph (Fin n) → List (CompleteEdge n) → SimpleGraph (Fin n)
  | G, [] => G
  | G, e::es => repairLabelReplay
      (if G.Reachable e.val.1 e.val.2 then G else G ⊔ singletonEdge e.val.1 e.val.2) es

theorem repairLabelReplay_exact {n : ℕ} (price : CheapPhysicalOffer n→ℝ)
    (G : SimpleGraph (Fin n)) (L : List (CheapPhysicalOffer n)) :
    repairLabelReplay G (L.map repairOfferEdge) = (repairChronoReplay price G L).1 := by
  induction L generalizing G with
  | nil => rfl
  | cons z zs ih =>
    by_cases he : G.Reachable (repairOfferEdge z).val.1 (repairOfferEdge z).val.2
    · simp [repairLabelReplay,repairChronoReplay,repairOfferEligible,he,ih]
    · simp [repairLabelReplay,repairChronoReplay,repairOfferEligible,repairOfferMerge,he,ih]

def repairDecodedGraph {n : ℕ} (s : SimpleGraph (Fin n) × PoissonRectangleSample (CheapPhysicalOffer n)) :
    SimpleGraph (Fin n) :=
  repairLabelReplay s.1 (List.ofFn (fun i => repairOfferEdge (s.2.2 i)))

theorem repairDecodedGraph_measurable {n : ℕ} : Measurable (repairDecodedGraph (n:=n)) := by
  let X := PoissonRectangleSample (CheapPhysicalOffer n)
  have hg (G : SimpleGraph (Fin n)) : Measurable (fun p : X => repairDecodedGraph (G,p)) := by
    intro S hS
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro k
    change MeasurableSet ((fun v : Fin k→CheapPhysicalOffer n =>
      repairLabelReplay G (List.ofFn (fun i => repairOfferEdge (v i)))) ⁻¹' S)
    have hE : Measurable (fun v : Fin k→CheapPhysicalOffer n =>
        fun i => repairOfferEdge (v i)) :=
      measurable_pi_lambda _ fun i => (measurable_fst.comp measurable_snd).comp (measurable_pi_apply i)
    exact ((measurable_of_finite (fun E : Fin k→CompleteEdge n =>
      repairLabelReplay G (List.ofFn E))).comp hE) hS
  exact poisson_measurable_finite_choice Prod.fst
    (fun k => (measurableSet_singleton k).preimage measurable_fst)
    (fun k p => repairDecodedGraph (k,p.2)) (fun k => (hg k).comp measurable_snd)

attribute [local irreducible] physicalRepairCausalCounts repairDecodedGraph physicalRepairAcceptWindow
def physicalCausalRepairRule {n : ℕ} (η : ℝ)
    (code : CheapPhysicalOffer n→ℕ→Bool) (hcode : Measurable code)
    (D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)) (hD : Measurable D)
    (G : (PoissonHistoryQuery n→ℕ) → SimpleGraph (Fin n)) (hG : Measurable G) :
    PoissonCountCausalRule n where
  decide p := decide (p.1∈physicalRepairAcceptWindow n η ∧
    repairOfferEligible (repairDecodedGraph (G p.2,
      D (physicalRepairCausalCounts η code hcode p.1.1 p.2))) p.1)
  measurable_decide := by
    have hd : Measurable (fun p : CheapPhysicalOffer n × (PoissonHistoryQuery n→ℕ) =>
      D (physicalRepairCausalCounts η code hcode p.1.1 p.2)) := hD.comp ((physicalRepairCausalCounts_joint η hcode).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have hg := repairDecodedGraph_measurable.comp ((hG.comp measurable_snd).prodMk hd)
    have he : Measurable (fun s : SimpleGraph (Fin n) × CompleteEdge n =>
      decide (¬s.1.Reachable s.2.val.1 s.2.val.2)) := measurable_of_finite _
    have HH := he.comp (hg.prodMk
      ((measurable_fst.comp measurable_snd).comp measurable_fst))
    have HW : Measurable (fun p : CheapPhysicalOffer n × (PoissonHistoryQuery n→ℕ) =>
        decide (p.1 ∈ physicalRepairAcceptWindow n η)) :=
      by
        have H : Measurable (fun p : CheapPhysicalOffer n × (PoissonHistoryQuery n→ℕ) =>
          if p.1∈physicalRepairAcceptWindow n η then true else false) :=
          (measurable_const (a:=true)).piecewise
          ((physicalRepairAcceptWindow_measurable n η).preimage measurable_fst)
          (measurable_const (a:=false))
        convert H using 1
    convert ((measurable_of_finite (Function.uncurry Bool.and)).comp (HW.prodMk HH)) using 1
    funext p
    simp only [Function.comp_apply,Function.uncurry,repairOfferEligible,repairOfferEdge]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]

#print axioms physicalCausalRepairRule
#print axioms repairLabelReplay_exact
#print axioms physicalRepair_pastStripe_lt_cap
#print axioms physicalRepairCausalCounts_joint
#print axioms physicalRepairCausalCounts_exact
end AABFluid
