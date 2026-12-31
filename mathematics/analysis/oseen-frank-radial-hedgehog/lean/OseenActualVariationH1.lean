import OseenActualVariationTrace
open MeasureTheory Filter Set Metric Function
noncomputable section
namespace OseenStability
open OseenRecovery
theorem variation_original_H1 (v:V→V) (h:smoothBallCore v) (ht:tangentCore v) (t:ℝ):
    H1Data (actualVariation v t) (actualVariationJet v t) := by
  have hunit:∀ᵐ x ∂volume.restrict Ball,vdot (actualVariation v t x) (actualVariation v t x)=1 := by
    filter_upwards [nonzeroAEBall] with x hx
    exact variation_unit v ht t x hx
  have hu:IntegrableOn (fun x=>vdot (actualVariation v t x) (actualVariation v t x)) Ball volume:=by
    apply (integrableOn_const (C:=(1:ℝ)) ballFinite).congr
    filter_upwards [hunit] with x hx
    exact hx.symm
  have hRm(i:Fin 3):Measurable (fun x=>radialCartesian x i):=
    (measurable_pi_apply i).div radius_continuous.measurable
  obtain ⟨hrv,hrj⟩:=H1Data_component radialCartesian radialGradient actualRadialH1 hRm (gradientEntryMeasurable radialCartesian)
  have hV(i:Fin 3):MemLp (fun x=>variationDelta v t x i) 2 (volume.restrict Ball):=
    (variation_delta_L2 v h t i).mono_measure Measure.restrict_le_self
  have hJ(i j:Fin 3):MemLp (fun x=>differenceJet (actualVariationJet v t) radialGradient x i j) 2 (volume.restrict Ball):=
    (variation_deltajet_L2 v h t i j).mono_measure Measure.restrict_le_self
  have hsumJ(i j:Fin 3):MemLp (fun x=>actualVariationJet v t x i j) 2 (volume.restrict Ball) := by
    apply ((hJ i j).add (hrj i j)).ae_eq
    apply Eventually.of_forall
    intro x
    simp [differenceJet,Pi.add_apply,Pi.sub_apply]
  have hs(i j:Fin 3):Integrable (fun x=>(actualVariationJet v t x i j)^2) (volume.restrict Ball):=(hsumJ i j).integrable_sq
  simp_rw [pow_two] at hs
  have hG:IntegrableOn (fun x=>frobSq (actualVariationJet v t x)) Ball volume := by
    unfold frobSq vdot
    exact (((((hs 0 0).add (hs 0 1)).add (hs 0 2)).add (((hs 1 0).add (hs 1 1)).add (hs 1 2))).add
      (((hs 2 0).add (hs 2 1)).add (hs 2 2)))
  refine ⟨hu,hG,?_⟩
  intro i j φ hφ hφc hφB
  have hr:=actualRadialH1.2.2 i j φ hφ hφc hφB
  have hv:=variation_weak_delta v h t i j φ hφ hφc
  have hleft0(x:V)(hx:x∉Ball):variationDelta v t x i*pd φ j x=0 := by
    have hh:φ=ᶠ[nhds x] 0:=notMem_tsupport_iff_eventuallyEq.mp (fun h=>hx (hφB h))
    unfold pd
    rw [hh.fderiv_eq]
    simp
  have hright0(x:V)(hx:x∉Ball):differenceJet (actualVariationJet v t) radialGradient x i j*φ x=0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h=>hx (hφB h)),mul_zero]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hleft0,←setIntegral_eq_integral_of_forall_compl_eq_zero hright0] at hv
  have hφm:MemLp φ 2 (volume.restrict Ball):=(mem_l2_cont_compact _ hφ.continuous hφc).mono_measure Measure.restrict_le_self
  have hdm:MemLp (pd φ j) 2 (volume.restrict Ball):=(mem_l2_cont_compact _ (pd_cont _ hφ j) (pd_support _ hφc j)).mono_measure Measure.restrict_le_self
  have hi1:Integrable (fun x=>variationDelta v t x i*pd φ j x) (volume.restrict Ball):=(hV i).integrable_mul hdm
  have hi2:Integrable (fun x=>radial x i*pd φ j x) (volume.restrict Ball):=(hrv i).integrable_mul hdm
  have hi3:Integrable (fun x=>differenceJet (actualVariationJet v t) radialGradient x i j*φ x) (volume.restrict Ball):=(hJ i j).integrable_mul hφm
  have hi4:Integrable (fun x=>radialGradient x i j*φ x) (volume.restrict Ball):=(hrj i j).integrable_mul hφm
  change (∫ x in Ball,radial x i*pd φ j x)=-(∫ x in Ball,radialGradient x i j*φ x) at hr
  change (∫ x in Ball,actualVariation v t x i*pd φ j x)=-(∫ x in Ball,actualVariationJet v t x i j*φ x)
  have hL:(fun x=>actualVariation v t x i*pd φ j x)=fun x=>variationDelta v t x i*pd φ j x+radial x i*pd φ j x := by
    funext x
    simp [variationDelta,differenceField,Pi.sub_apply]
    ring
  have hR:(fun x=>actualVariationJet v t x i j*φ x)=fun x=>differenceJet (actualVariationJet v t) radialGradient x i j*φ x+radialGradient x i j*φ x := by
    funext x
    simp [differenceJet,Pi.sub_apply]
    ring
  rw [hL,hR,integral_add hi1 hi2,integral_add hi3 hi4,hv,hr]
  ring

#print axioms variation_original_H1
end OseenStability
