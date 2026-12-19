import AABActualMomentCancellation

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

variable {E : Type*} [Fintype E]

def edgeSecondCross (h : ℝ) (F : Replay E) (e : E) (a : ℝ) (u : OfferSample E) : ℝ :=
  replayLeftError (windowVolume h) h F u a *
     (physicalRateFactor e a u * ∫ w,F e (a,priorOffers a u,w) ∂unitUniform)

def replayTerminalError (h : ℝ) (F : Replay E) (u : OfferSample E) : ℝ :=
  (∑ e,replayJump h F u e) - ∫ a,replayRate F u a ∂windowVolume h

theorem actual_replay_ito_isometry (h : ℝ) (h0 : 0 ≤ h) (hh : h < 1)
    (F : Replay E) (hF : ∀ e, Measurable (F e))
    (hi : ∀ e, Integrable (fun z : OfferTest E =>
        physicalRateFactor e z.1 z.2.1 * weightedReplay h F e z)
        ((windowVolume h).prod ((genuineMarkedArrival E).prod unitUniform)))
    (hi' : ∀ e, Integrable (Function.uncurry (edgeSecondCross h F e))
        ((windowVolume h).prod (genuineMarkedArrival E)))
    (hcross : ∀ e, Integrable
      (fun u => replayLeftError (windowVolume h) h F u (u e).1 * replayJump h F u e)
        (genuineMarkedArrival E))
    (hsq : ∀ e, Integrable (fun u => (replayJump h F u e)^2) (genuineMarkedArrival E))
    (hRate : ∀ᵐ u ∂genuineMarkedArrival E, Integrable (replayRate F u) (windowVolume h)) :
    (∫ u,(replayTerminalError h F u)^2 ∂genuineMarkedArrival E) =
      ∑ e, ∫ u,(replayJump h F u e)^2 ∂genuineMarkedArrival E := by
  let m := genuineMarkedArrival E
  let W := windowVolume h
  let left := replayLeftError W h F
  let X := replayJump h F
  let B := replayRate F
  let G := edgeSecondCross h F
  have hx (e) : (∫ u,left u (u e).1 * X u e ∂m) = ∫ u,∫ a,G e a u ∂W ∂m := by
    refine (genuine_weighted_cross_edge e h0 hh F hF (hi e)).trans ?_
    exact integral_integral_swap (hi' e)
  have hsum (u : OfferSample E) (a : ℝ) :
      (∑ e, G e a u) = left u a * replayRateStrict F u a := by
    unfold G edgeSecondCross left
    rw [← Finset.mul_sum,physicalRateFactor_replayRateStrict]
  have hmain (u : OfferSample E) :
      (∫ a,left u a * B u a ∂W) = ∫ a, ∑ e,G e a u ∂W := by
    apply integral_congr_ae
    filter_upwards [replayRate_weak_ae W F u] with a ha
    rw [hsum]
    exact congrArg _ ha
  have hFub (e : E) : Integrable (fun u => ∫ a,G e a u ∂W) m :=
    (hi' e).integral_prod_right
  have hEff : (fun u => ∫ a,left u a * B u a ∂W) =ᵐ[m]
      (fun u => ∑ e, ∫ a,G e a u ∂W) := by
    have hpts (e : E) : ∀ᵐ u ∂m, Integrable (fun a => G e a u) W :=
      (hi' e).prod_left_ae
    have hp : ∀ᵐ u ∂m, ∀ e : E, Integrable (fun a => G e a u) W :=
      Filter.eventually_all.mpr hpts
    filter_upwards [hp] with u hu
    exact (hmain u).trans (integral_finset_sum _ (fun e _ => hu e))
  have hc : Integrable (fun u => ∫ a,left u a * B u a ∂W) m :=
    (integrable_finset_sum _ (fun e _ => hFub e)).congr hEff.symm
  have hi0 : Integrable (fun u => ∑ e,(X u e)^2) m :=
    integrable_finset_sum _ (fun e _ => hsq e)
  have hii : Integrable (fun u => ∑ e,left u (u e).1 * X u e) m :=
    integrable_finset_sum _ (fun e _ => hcross e)
  have hp := actual_genuine_paths_compensated_square W X B hRate
  have hp' : (fun u => (replayTerminalError h F u)^2) =ᵐ[m]
      (fun u => (∑ e,(X u e)^2) + 2*(∑ e,left u (u e).1 * X u e) - 2*(∫ a,left u a * B u a ∂W)) := by
    filter_upwards [hp] with u hu
    exact hu
  change (∫ u,(replayTerminalError h F u)^2 ∂m) = ∑ e, ∫ u,(X u e)^2 ∂m
  rw [integral_congr_ae hp']
  have hs0 : (∫ u,(∑ e,(X u e)^2) + 2*(∑ e,left u (u e).1 * X u e) -
      2*(∫ a,left u a * B u a ∂W) ∂m) =
      (∫ u,(∑ e,(X u e)^2) + 2*(∑ e,left u (u e).1 * X u e) ∂m) -
      ∫ u,2*(∫ a,left u a * B u a ∂W) ∂m :=
    integral_sub (hi0.add (hii.const_mul 2)) (hc.const_mul 2)
  have hs1 : (∫ u,(∑ e,(X u e)^2) + 2*(∑ e,left u (u e).1 * X u e) ∂m) =
      (∫ u,(∑ e,(X u e)^2) ∂m) + ∫ u,2*(∑ e,left u (u e).1 * X u e) ∂m :=
    integral_add hi0 (hii.const_mul 2)
  rw [hs0,hs1,integral_const_mul,integral_const_mul,
    integral_finset_sum _ (fun e _ => hsq e),integral_finset_sum _ (fun e _ => hcross e),
    integral_congr_ae hEff, integral_finset_sum _ (fun e _ => hFub e)]
  change (∑ e, ∫ u,(X u e)^2 ∂m) +
    2*(∑ e, ∫ u,left u (u e).1 * X u e ∂m) -
    2*(∑ e, ∫ u,∫ a,G e a u ∂W ∂m) = _
  have hxe : (∑ e, ∫ u,left u (u e).1 * X u e ∂m) =
    ∑ e, ∫ u,∫ a,G e a u ∂W ∂m := Finset.sum_congr rfl (fun e _ => hx e)
  rw [hxe]
  ring

#print axioms actual_replay_ito_isometry
end AABFluid
