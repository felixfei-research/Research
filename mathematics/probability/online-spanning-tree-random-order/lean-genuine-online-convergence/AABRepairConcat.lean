import AABRepairMainValue
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {V : Type*} [Finite V]

theorem repairOfferGraph_append (l r : List (Offer V)) :
    OfferGraph (l++r) = OfferGraph l ⊔ OfferGraph r := by
  induction l with
  | nil => simp [OfferGraph]
  | cons o l ih =>
    simp only [List.cons_append,OfferGraph,ih]
    ac_rfl

theorem repairRunStage_append (U A : SimpleGraph V) (l r : List (Offer V)) :
    runStage U A (l++r) = runStage U (runStage (U ⊔ OfferGraph r) A l) r := by
  induction l generalizing A with
  | nil => rfl
  | cons o l ih =>
    simp only [List.cons_append,runStage,repairOfferGraph_append]
    rw [ih]
    congr 3
    ac_rfl

theorem repairStageSpend_append (U A : SimpleGraph V) (l r : List (PaidOffer V)) :
    stageSpend U A (l++r) =
      stageSpend (U⊔OfferGraph (r.map PaidOffer.offer)) A l +
      stageSpend U (runStage (U⊔OfferGraph (r.map PaidOffer.offer)) A (l.map PaidOffer.offer)) r := by
  classical
  induction l generalizing A with
  | nil => simp [stageSpend,runStage]
  | cons o l ih =>
    have hG : U ⊔ OfferGraph ((l++r).map PaidOffer.offer) =
      (U ⊔ OfferGraph (r.map PaidOffer.offer)) ⊔ OfferGraph (l.map PaidOffer.offer) := by
      simp only [List.map_append,repairOfferGraph_append]
      ac_rfl
    rw [List.cons_append,stageSpend,stageSpend,ih,hG]
    simp only [List.map_cons,runStage]
    ring

#print axioms repairStageSpend_append
