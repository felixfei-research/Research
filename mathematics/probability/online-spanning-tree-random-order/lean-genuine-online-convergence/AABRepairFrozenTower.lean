import AABRepairGraphMeas
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}
set_option maxHeartbeats 1500000

local instance : MeasurableSpace (SimpleGraph (Fin n)) := ⊤
local instance : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem actualFrozen_residual_tower [Nonempty (Fin n)] {t s p q δ : ℝ}
    (ht : 0 ≤ t) (ht1 : t < 1) (hts : t ≤ s) (hs : s ≤ 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hmass : (s-t)*p/(1-t) = choosePrice q/(2*n*δ))
    (A : OfferSample (CompleteEdge n) → SimpleGraph (Fin n)) (hA : Measurable A) :
    (∫ u, residual (actualStageGraph t s p (A (currentOffers t u)) u) ∂genuineMarkedArrival (CompleteEdge n)) =
      ∫ u, ∫ y, ((actualFrozenStage ht ht1 hts hs hp hp1 hmass (A (currentOffers t u)) u).r y : ℝ)
        ∂(actualFrozenStage ht ht1 hts hs hp hp1 hmass (A (currentOffers t u)) u).law
        ∂genuineMarkedArrival (CompleteEdge n) := by
  let E := CompleteEdge n
  let f (z : OfferSample E × OfferSample E) := residual (actualStageGraph t s p (A z.1) z.2)
  let F (z : OfferSample E × OfferSample E) :=
    f (currentOffers t z.1,refillUnseenTape t z)
  have hF0 : Measurable f :=
    (measurable_of_countable (residual (n:=n))).comp
      ((actualStageGraph_joint_measurable t s p).comp
        ((hA.comp measurable_fst).prodMk measurable_snd))
  have hcur : Measurable (currentOffers (E:=E) t) :=
    (current_offers_past (E:=E) t).mono (markedPast_le t) le_rfl
  have hF : Measurable F := hF0.comp ((hcur.comp measurable_fst).prodMk (refillUnseenTape_measurable t))
  letI : IsProbabilityMeasure (suffixOfferLaw t) := suffixOfferLaw_probability t ht ht1
  letI : IsProbabilityMeasure (independentTapeSuffixLaw t E) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : E => suffixOfferLaw t))
  have hi : Integrable F ((genuineMarkedArrival E).prod (independentTapeSuffixLaw t E)) := by
    refine (integrable_const (n:ℝ)).mono hF.aestronglyMeasurable ?_
    apply ae_of_all
    intro z
    dsimp [F,f]
    rw [abs_of_nonneg (residual_nonneg _),abs_of_nonneg (Nat.cast_nonneg n)]
    exact residual_size _
  rw [genuine_frozen_suffix_tower ht ht1 f hF0,show (fun z => f (currentOffers t z.1,refillUnseenTape t z)) = F by rfl,
      integral_prod F hi]
  congr 1
  funext u
  congr 1
  funext y
  change residual (actualStageGraph t s p (A (currentOffers t u)) (refillUnseenTape t (u,y))) = _
  exact enum_residual _ ((actualFrozenStage ht ht1 hts hs hp hp1 hmass (A (currentOffers t u)) u).labels y)

#print axioms actualFrozen_residual_tower
