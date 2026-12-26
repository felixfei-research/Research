import LondonActualCompactMovingCoulomb
import LondonActualNeutralSpectatorGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]

/-- Absolute Coulomb-form integrability and absence of collision
almost everywhere on a literal compact spatial wave, for a moving
center depending on any other physical coordinates. -/
theorem actual_london_compact_coordinate_coulomb (hDim:Module.finrank ℝ E=3)
    (F:(S→E)→ℝ)(hF:Continuous F)(hFS:HasCompactSupport F)(i:S)
    (c:(LondonExceptOne i→E)→E)(hc:Measurable c):
    let sp:=londonSingleCoordinateSplit (X:=E) i
    let ν:=londonManyMeasure μ S
    Integrable (fun q:S→E=>londonCoulombKernel (q i) (c (sp q).2)*(F q)^2) ν ∧
    (∀ᵐq:S→E ∂ν,q i≠c (sp q).2):=by
  intro sp ν
  let ρ:=londonManyMeasure μ (LondonExceptOne i)
  have hsp:MeasurePreserving sp ν (μ.prod ρ):=london_single_coordinate_split_preserving μ i
  obtain ⟨R,hR,hRS⟩:=london_many_compact_radius F hFS
  let C:=closedBall (0:E) R
  let K:={x:S→E|∀k:S,x k∈C}
  have hK:IsCompact K:=isCompact_pi_infinite (fun _:S=>isCompact_closedBall (0:E) R)
  obtain ⟨B0,hB0⟩:=hK.exists_bound_of_continuousOn hF.continuousOn
  let B:=max 0 B0
  have hB:∀q:S→E,|F q|≤B:=by
    intro q
    by_cases h:q∈K
    · exact (hB0 q h).trans (le_max_right _ _)
    · have H:∃k:S,R<‖q k‖:=by
        by_contra Hn
        apply h
        intro k
        have Hk:‖q k‖≤R:=le_of_not_gt (fun hh=>Hn ⟨k,hh⟩)
        simpa [C,mem_closedBall,dist_zero_right] using Hk
      obtain ⟨k,hk⟩:=H
      rw [hRS q k hk.le,abs_zero]
      exact le_max_left _ _
  let G:=F ∘ sp.symm
  let K':=Set.univ.pi (fun _:LondonExceptOne i=>C)
  have hK'M:MeasurableSet K':=(measurableSet_pi (Set.to_countable _) ).2
    (Or.inl (fun k _=>measurableSet_closedBall))
  have hK'finite:ρ K'<⊤:=by
    unfold ρ londonManyMeasure K'
    rw [Measure.pi_pi]
    exact ENNReal.prod_lt_top (fun k _=>measure_closedBall_lt_top)
  have hGZ(x:E)(z:LondonExceptOne i→E)(hz:z∉K'):G (x,z)=0:=by
    have H:∃k:LondonExceptOne i,R<‖z k‖:=by
      by_contra Hn
      apply hz
      intro k _
      have Hk:‖z k‖≤R:=le_of_not_gt (fun hh=>Hn ⟨k,hh⟩)
      simpa [C,mem_closedBall,dist_zero_right] using Hk
    obtain ⟨k,hk⟩:=H
    have hC:(sp.symm (x,z)) k.1=z k:=congrFun (congrArg Prod.snd (sp.apply_symm_apply (x,z))) k
    exact hRS _ k.1 (by rw [hC];exact hk.le)
  have hGT(x:E)(z:LondonExceptOne i→E)(hx:R≤‖x‖):G (x,z)=0:=by
    have hC:(sp.symm (x,z)) i=x:=congrArg Prod.fst (sp.apply_symm_apply (x,z))
    exact hRS _ i (by rwa [hC])
  have H:=actual_london_compact_moving_coulomb μ ρ hDim c hc G (hF.measurable.comp sp.symm.measurable)
    (le_max_left _ _) hR.le (fun q=>hB (sp.symm q)) K' hK'M hK'finite hGT hGZ
  refine ⟨?_,?_⟩
  · have HH:=hsp.integrable_comp_of_integrable H.1
    have hEq:((fun q:E×(LondonExceptOne i→E)=>londonCoulombKernel q.1 (c q.2)*(G q)^2) ∘ sp)=
      fun q:S→E=>londonCoulombKernel (q i) (c (sp q).2)*(F q)^2:=by
      funext q
      simp [Function.comp_apply,G,show (sp q).1=q i from rfl]
    rwa [hEq] at HH
  · have hBad:MeasurableSet {q:E×(LondonExceptOne i→E)|q.1≠c q.2}:=
      (measurableSet_eq_fun measurable_fst (hc.comp measurable_snd)).compl
    have HA:= (ae_map_iff hsp.measurable.aemeasurable hBad).1 (by rw [hsp.map_eq];exact H.2)
    exact HA

/-- Arbitrarily translated fixed-nucleus attraction. -/
theorem actual_london_compact_nuclear_coulomb (hDim:Module.finrank ℝ E=3)
    (F:(S→E)→ℝ)(hF:Continuous F)(hFS:HasCompactSupport F)(i:S)(a b:E):
    Integrable (fun q:S→E=>londonCoulombKernel (a+q i) b*(F q)^2) (londonManyMeasure μ S) ∧
    (∀ᵐq:S→E ∂londonManyMeasure μ S,a+q i≠b):=by
  have H:=actual_london_compact_coordinate_coulomb μ hDim F hF hFS i (fun _=>b-a) measurable_const
  have hEq(q:S→E):londonCoulombKernel (a+q i) b=londonCoulombKernel (q i) (b-a):=by
    unfold londonCoulombKernel
    rw [show a+q i-b=q i-(b-a) by abel]
  refine ⟨?_,?_⟩
  · simp_rw [hEq];exact H.1
  · filter_upwards [H.2] with q hq
    intro h
    apply hq
    change q i=b-a
    rw [←h];abel

/-- Arbitrarily translated distinct-coordinate pair repulsion. -/
theorem actual_london_compact_pair_coulomb (hDim:Module.finrank ℝ E=3)
    (F:(S→E)→ℝ)(hF:Continuous F)(hFS:HasCompactSupport F)(i j:S)(hij:i≠j)(a b:E):
    Integrable (fun q:S→E=>londonCoulombKernel (a+q i) (b+q j)*(F q)^2) (londonManyMeasure μ S) ∧
    (∀ᵐq:S→E ∂londonManyMeasure μ S,a+q i≠b+q j):=by
  let c:=fun z:LondonExceptOne i→E=>b+z ⟨j,Ne.symm hij⟩-a
  have hc:Measurable c:=by unfold c;fun_prop
  have H:=actual_london_compact_coordinate_coulomb μ hDim F hF hFS i c hc
  have hEq(q:S→E):londonCoulombKernel (a+q i) (b+q j)=londonCoulombKernel (q i) (c ((londonSingleCoordinateSplit (X:=E) i) q).2):=by
    unfold londonCoulombKernel c
    change ‖a+q i-(b+q j)‖⁻¹=‖q i-(b+q j-a)‖⁻¹
    rw [show a+q i-(b+q j)=q i-(b+q j-a) by abel]
  refine ⟨?_,?_⟩
  · simp_rw [hEq];exact H.1
  · filter_upwards [H.2] with q hq
    intro h
    apply hq
    change q i=b+q j-a
    rw [←h];abel
#print axioms actual_london_compact_coordinate_coulomb
#print axioms actual_london_compact_nuclear_coulomb
#print axioms actual_london_compact_pair_coulomb
end
end LondonLower
