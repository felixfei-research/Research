import WassersteinBoundedLp
import WassersteinPhysicalBounds
import WassersteinCouplingUpper

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap

def transportedVelocity (T : ℕ → Plane → Plane) (n : ℕ) (z : Plane) : E2 :=
  E2mk (((pairQuantile (n+1) (T n z)).1-z.1)/scale (n+1))
       (((pairQuantile (n+1) (T n z)).2-z.2)/scale (n+1))

def driftVelocity (T : ℕ → Plane → Plane) (n : ℕ) (z : Plane) : E2 :=
  E2mk (((T n z).1-z.1)/scale (n+1)) (((T n z).2-z.2)/scale (n+1))

theorem transportedVelocity_split (T : ℕ→Plane→Plane) (n : ℕ) :
    transportedVelocity T n = pairedVelocity n ∘ T n + driftVelocity T n := by
  funext z
  apply WithLp.ofLp_injective
  change (_,_) = (_+_,_+_)
  unfold pairQuantile
  simp only
  congr 1
  · change (normalizedQuantile (n+1) (T n z).1-z.1)/scale (n+1) =
      (normalizedQuantile (n+1) (T n z).1-(T n z).1)/scale (n+1) + ((T n z).1-z.1)/scale (n+1)
    ring
  · change (normalizedQuantile (n+1) (T n z).2-z.2)/scale (n+1) =
      (normalizedQuantile (n+1) (T n z).2-(T n z).2)/scale (n+1) + ((T n z).2-z.2)/scale (n+1)
    ring

theorem actual_scaled_cost_upper (p : ℝ≥0∞) (T : Plane→Plane)
    (hT : MeasurePreserving T gaussian2 gaussian2) (n : ℕ) :
    ENNReal.ofReal (1/scale (n+1)) * actualWasserstein p gaussian2 (jointSumLaw (n+1)) ≤
      eLpNorm (transportedVelocity (fun _ => T) n) p gaussian2 := by
  let Q := pairQuantile (n+1)
  have hm : Measurable (Q ∘ T) := (pairQuantile_meas _ (by omega)).comp hT.measurable
  have hl : gaussian2.map (Q∘T) = jointSumLaw (n+1) := by
    rw [←Measure.map_map (pairQuantile_meas _ (by omega)) hT.measurable, hT.map_eq]
    exact pairQuantile_law _ (by omega)
  refine (mul_le_mul_left' (graph_coupling_upper p gaussian2 _ (Q∘T) hm hl) _).trans_eq ?_
  let h (z : Plane) := physicalDistance z (Q (T z))
  have Hs : 0 < scale (n+1) := scale_pos _ (by omega)
  have Hc : (ENNReal.ofReal (1/scale (n+1))) =
      ‖(1/scale (n+1) : ℝ)‖ₑ := (Real.enorm_eq_ofReal (by positivity)).symm
  rw [Hc, ← eLpNorm_const_smul]
  apply eLpNorm_congr_norm_ae
  apply Eventually.of_forall
  intro z
  have hs : (1/scale (n+1))≥0 := by positivity
  change ‖(1/scale (n+1):ℝ) • physicalDistance z (Q (T z))‖ = _
  rw [norm_smul,Real.norm_of_nonneg hs]
  change (1/scale (n+1))*‖Real.sqrt ((z.1-(Q (T z)).1)^2+(z.2-(Q (T z)).2)^2)‖ = _
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  unfold transportedVelocity
  rw [E2_norm]
  change (1/scale (n+1))*Real.sqrt ((z.1-(Q (T z)).1)^2+(z.2-(Q (T z)).2)^2) =
    Real.sqrt ((((Q (T z)).1-z.1)/scale (n+1))^2+(((Q (T z)).2-z.2)/scale (n+1))^2)
  rw [show ((Q (T z)).1-z.1)/scale (n+1) = (1/scale (n+1))*(z.1-(Q (T z)).1)*(-1) by ring,
      show ((Q (T z)).2-z.2)/scale (n+1) = (1/scale (n+1))*(z.2-(Q (T z)).2)*(-1) by ring]
  rw [show ((1 / scale (n+1) * (z.1 - (Q (T z)).1) * -1)^2 +
      (1 / scale (n+1) * (z.2 - (Q (T z)).2) * -1)^2) =
      (1/scale (n+1))^2 * ((z.1-(Q (T z)).1)^2+(z.2-(Q (T z)).2)^2) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs]

end HermiteGap
