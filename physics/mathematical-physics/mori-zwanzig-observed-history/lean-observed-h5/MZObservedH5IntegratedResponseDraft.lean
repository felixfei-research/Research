import MZObservedDuhamelGraphDraft

open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

set_option maxHeartbeats 1400000 in
theorem original_feedback_integrated_Duhamel_H5
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (ρ : ℝ) {g : H} {q : ℝ → H} {r : ℝ → E}
    (h : OriginalFeedbackHistory U J ρ g 0 r q) (t : ℝ) (ht : 0≤t) :
    primitive (feedbackOrbit U g) t =
      primitive (fun s=>q s+J (r s)) t +
        MZRawDyson.forcingU U (fun s=>J ((ρ:ℂ) • primitive r s-r s)) t := by
  let j := J.toContinuousLinearMap
  let X := primitive (fun s=>q s+j (r s))
  let f := fun s=>j ((ρ:ℂ) • primitive r s-r s)
  let W := MZRawDyson.forcingU U f
  let T := t+1
  let w := fun s=>W (MZRawDyson.cutTime T s)
  let x := X+w
  have hT : 0<T := by dsimp [T]; linarith
  have hrC := locallyIntegrable_continuous_primitive r h.2.2.1
  have hxL : LocallyIntegrable (fun s=>q s+j (r s)) volume :=
    h.1.locallyIntegrable.add (locallyIntegrable_iff.mpr
      (fun K hK => j.integrable_comp (h.2.2.1.integrableOn_isCompact hK)))
  have hXC : Continuous X := locallyIntegrable_continuous_primitive _ hxL
  have hfl : LocallyIntegrable f volume :=
    locallyIntegrable_iff.mpr (fun K hK=>j.integrable_comp
      (((hrC.const_smul (ρ:ℂ)).locallyIntegrable.sub h.2.2.1).integrableOn_isCompact hK))
  have hfI (s : ℝ) (hs : 0≤s) : IntegrableOn f (Ioc 0 s) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp (locInt_interval _ hfl _ _)
  have hwC : Continuous w := (observed_forcing_continuous_on U hU hc T hT.le f (hfI T hT.le)).comp_continuous
    (observed_cutTime_continuous T) (observed_cutTime_mem T hT.le)
  have hw (s : ℝ) (hs : s∈Icc 0 T) : w s=W s := by
    change W (MZRawDyson.cutTime T s)=W s
    rw [observed_cutTime_eq T s hs]
  have hpw (s : ℝ) (hs : s∈Icc 0 T) : primitive w s=primitive W s := by
    unfold primitive
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' : y∈Icc 0 s := by simpa only [uIcc_of_le hs.1] using hy
    exact hw y ⟨hy'.1,hy'.2.trans hs.2⟩
  have hGraph (s : ℝ) (hs : s∈Icc 0 T) :
      InGeneratorGraph U (primitive x s) (x s-s • g) := by
    have hW' := observed_forcing_integrated_graph U hU hc f s hs.1 (hfI s hs.1)
    have hXin (s : ℝ) (hs : s∈Icc 0 T) :
        InGeneratorGraph U (primitive X s) (X s-s • g+primitive f s) := by
      have hX' := feedback_integrated_initial_source_graph U J hU.1 hc hU.2.2 hU.2.1 ρ h s hs.1
      have hEq : X s=primitive q s+j (primitive r s) :=
        primitive_add_observed J s hs.1 q r h.1
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp (locInt_interval _ h.2.2.1 _ _))
      have hFun : (fun y => primitive q y+J (primitive r y)) =ᵐ[volume.restrict (Ioc 0 s)] X := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        exact (primitive_add_observed J y hy.1.le q r h.1
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.1.le).mp (locInt_interval _ h.2.2.1 _ _))).symm
      have hfunEq : primitive (fun y => primitive q y+J (primitive r y)) s=primitive X s :=
        feedback_primitive_congr_window hFun ⟨hs.1,le_rfl⟩
      rw [hfunEq] at hX'
      have hpf' : primitive f s=j ((ρ:ℂ) • primitive (primitive r) s-primitive r s) := by
        have hl : LocallyIntegrable ((ρ:ℂ) • primitive r-r) volume :=
          ((hrC.const_smul (ρ:ℂ)).locallyIntegrable).sub h.2.2.1
        change primitive (fun y=>j ((((ρ:ℂ) • primitive r)-r) y)) s=_
        rw [feedback_primitive_CLM j _ hl,
          feedback_primitive_sub_loc _ _ (show LocallyIntegrable ((ρ:ℂ) • primitive r) volume from
            (hrC.const_smul (ρ:ℂ)).locallyIntegrable) h.2.2.1,feedback_primitive_const_smul]
      rw [hEq,hpf',map_sub]
      convert hX' using 1
      change primitive q s+j (primitive r s)-s • g+
        (j ((ρ:ℂ) • primitive (primitive r) s)-j (primitive r s)) =
        primitive q s-s • g+j ((ρ:ℂ) • primitive (primitive r) s)
      abel
    have hg := generatorGraph_add U (hXin s hs) hW'
    rw [show primitive x s=primitive X s+primitive w s from
      feedback_primitive_add_loc _ _ hXC.locallyIntegrable hwC.locallyIntegrable _,
      hpw s hs]
    convert hg using 1
    change X s+w s-s • g = X s-s • g+primitive f s+(W s-primitive f s)
    rw [hw s hs]
    abel
  have hSol := observed_primitive_Cauchy_unique U hU.1 hc hU.2.2 hU.2.1 g x
    (hXC.add hwC) T hT hGraph t ⟨ht,by dsimp [T]; linarith⟩
  change X t+w t=primitive (feedbackOrbit U g) t at hSol
  rw [hw t ⟨ht,by dsimp [T]; linarith⟩] at hSol
  exact hSol.symm

#print axioms original_feedback_integrated_Duhamel_H5
end MZResidue
