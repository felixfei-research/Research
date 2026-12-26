import ChasmanActualArbitraryRadiusCore

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 2400000

def plateTranslatedDomain {d:ℕ}(b:Fin d→ℝ)(Ω:Set (Fin d→ℝ)):Set (Fin d→ℝ):=
  (fun x=>x+b) ⁻¹' Ω

lemma plate_translatedDomain_measurable {d:ℕ}{b:Fin d→ℝ}{Ω:Set (Fin d→ℝ)}
    (hΩ:MeasurableSet Ω):MeasurableSet (plateTranslatedDomain b Ω):=
  hΩ.preimage (measurable_id.add measurable_const)

lemma plate_translation_map_restrict {d:ℕ}(b:Fin d→ℝ){Ω:Set (Fin d→ℝ)}
    (hΩ:MeasurableSet Ω):
    Measure.map (Homeomorph.addRight b) (volume.restrict (plateTranslatedDomain b Ω))=
      volume.restrict Ω:=by
  let e:=Homeomorph.addRight b
  change Measure.map e (volume.restrict (e ⁻¹' Ω))=_
  rw [←Measure.restrict_map e.continuous.measurable hΩ]
  change (Measure.map (fun x:Fin d→ℝ=>x+b) volume).restrict Ω=_
  rw [map_add_right_eq_self]

lemma plate_translation_integral {d:ℕ}(b:Fin d→ℝ){Ω:Set (Fin d→ℝ)}
    (hΩ:MeasurableSet Ω)(f:(Fin d→ℝ)→ℝ):
    (∫x in plateTranslatedDomain b Ω,f (x+b))=(∫y in Ω,f y):=by
  have H:=(Homeomorph.addRight b).toMeasurableEquiv.measurableEmbedding.integral_map
    (μ:=volume.restrict (plateTranslatedDomain b Ω)) f
  change (∫y,f y ∂Measure.map (Homeomorph.addRight b) (volume.restrict (plateTranslatedDomain b Ω)))=_ at H
  rw [plate_translation_map_restrict b hΩ] at H
  exact H.symm

lemma plate_translation_memLp {d:ℕ}(b:Fin d→ℝ){Ω:Set (Fin d→ℝ)}
    (hΩ:MeasurableSet Ω){f:(Fin d→ℝ)→ℝ}(hf:MemLp f 2 (volume.restrict Ω)):
    MemLp (fun x=>f (x+b)) 2 (volume.restrict (plateTranslatedDomain b Ω)):=by
  let e:=Homeomorph.addRight b
  have H:MemLp f 2 (Measure.map e (volume.restrict (plateTranslatedDomain b Ω))):=by
    rw [plate_translation_map_restrict b hΩ];exact hf
  exact H.comp_of_map e.continuous.measurable.aemeasurable

lemma plate_partial_translation {d:ℕ}(b:Fin d→ℝ){φ:(Fin d→ℝ)→ℝ}
    (hφ:ContDiff ℝ 1 φ)(j:Fin d)(x:Fin d→ℝ):
    platePartial (fun y=>φ (y+b)) j x=platePartial φ j (x+b):=by
  let X:=Fin d→ℝ
  have h1:HasFDerivAt (fun y:X=>y+b) (ContinuousLinearMap.id ℝ X) x:=
    (hasFDerivAt_id (𝕜:=ℝ) x).add_const b
  have h2:HasFDerivAt φ (fderiv ℝ φ (x+b)) (x+b):=((hφ.differentiable le_rfl) _).hasFDerivAt
  have h3:HasFDerivAt (fun y:X=>φ (y+b)) ((fderiv ℝ φ (x+b)).comp (ContinuousLinearMap.id ℝ X)) x:=h2.comp x h1
  unfold platePartial
  rw [h3.fderiv]
  rfl

theorem plate_weak_partial_translation {d:ℕ}(b:Fin d→ℝ){Ω:Set (Fin d→ℝ)}
    (hΩ:MeasurableSet Ω)(j:Fin d){F G:(Fin d→ℝ)→ℝ}
    (hW:PlateWeakPartialOn Ω j F G):
    PlateWeakPartialOn (plateTranslatedDomain b Ω) j (fun x=>F (x+b)) (fun x=>G (x+b)):=by
  intro φ hφ hφS hφΩ
  let e:=Homeomorph.addRight b
  let ψ:=fun y:(Fin d→ℝ)=>φ (y-b)
  have hψ:ContDiff ℝ 1 ψ:=hφ.comp (contDiff_id.sub contDiff_const)
  have he:ψ=φ∘e.symm:=by funext y;rfl
  have hψS:HasCompactSupport ψ:=by rw [he];exact hφS.comp_homeomorph e.symm
  have hψΩ:tsupport ψ⊆Ω:=by
    rw [he,tsupport,Function.support_comp_eq_preimage,←e.symm.preimage_closure]
    intro y hy
    change e.symm y∈tsupport φ at hy
    have H:=hφΩ hy
    change e (e.symm y)∈Ω at H
    rwa [e.apply_symm_apply] at H
  have hψE(x:Fin d→ℝ):ψ (x+b)=φ x:=by simp [ψ]
  have hψD(x:Fin d→ℝ):platePartial ψ j (x+b)=platePartial φ j x:=by
    have H:=plate_partial_translation (-b) hφ j (x+b)
    simpa [ψ,sub_eq_add_neg] using H
  have W:=hW ψ hψ hψS hψΩ
  have EL:(fun x=>F (x+b)*platePartial φ j x)=(fun x=>F (x+b)*platePartial ψ j (x+b)):=by
    funext x;rw [hψD]
  have ER:(fun x=>G (x+b)*φ x)=(fun x=>G (x+b)*ψ (x+b)):=by
    funext x;rw [hψE]
  rw [EL,ER,plate_translation_integral b hΩ (fun y=>F y*platePartial ψ j y),
    plate_translation_integral b hΩ (fun y=>G y*ψ y),W]

theorem plate_weakH2_translation {d:ℕ}(b:Fin d→ℝ){Ω:Set (Fin d→ℝ)}
    (hΩ:MeasurableSet Ω){F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}
    {H:Fin d→Fin d→(Fin d→ℝ)→ℝ}(hH:PlateWeakH2 Ω F G H):
    PlateWeakH2 (plateTranslatedDomain b Ω) (fun x=>F (x+b))
      (fun j x=>G j (x+b)) (fun j k x=>H j k (x+b)):=
  ⟨plate_translation_memLp b hΩ hH.1,
    fun j=>plate_translation_memLp b hΩ (hH.2.1 j),
    fun j k=>plate_translation_memLp b hΩ (hH.2.2.1 j k),
    fun j=>plate_weak_partial_translation b hΩ j (hH.2.2.2.1 j),
    fun j k=>plate_weak_partial_translation b hΩ k (hH.2.2.2.2 j k)⟩

lemma plate_rayleigh_translation_mem {d:ℕ}(b:Fin d→ℝ){Ω:Set (Fin d→ℝ)}
    (hΩ:MeasurableSet Ω){σ τ q:ℝ}(hq:q∈plateRayleighSet Ω σ τ):
    q∈plateRayleighSet (plateTranslatedDomain b Ω) σ τ := by
  obtain ⟨F,G,H,hH,hmean,hm,rfl⟩:=hq
  refine ⟨fun x=>F (x+b),fun j x=>G j (x+b),fun j k x=>H j k (x+b),
    plate_weakH2_translation b hΩ hH,?_,?_,?_⟩
  · rw [plate_translation_integral b hΩ F,hmean]
  · rw [plate_translation_integral b hΩ (fun y=>F y^2)];exact hm
  · change _=(∫x in plateTranslatedDomain b Ω,plateWeakEnergy σ τ G H (x+b)) /
      (∫x in plateTranslatedDomain b Ω,(F (x+b))^2)
    rw [plate_translation_integral b hΩ (plateWeakEnergy σ τ G H),
      plate_translation_integral b hΩ (fun y=>F y^2)]

/-- Actual weak-H² Rayleigh infimum invariant under arbitrary Euclidean
translation. This yields the converse part of exact ball rigidity. -/
theorem plate_firstRayleigh_translation {d:ℕ}(b:Fin d→ℝ){Ω:Set (Fin d→ℝ)}
    (hΩ:MeasurableSet Ω)(σ τ:ℝ):
    plateFirstRayleigh (plateTranslatedDomain b Ω) σ τ=plateFirstRayleigh Ω σ τ:=by
  unfold plateFirstRayleigh
  congr 1
  apply subset_antisymm
  · intro q hq
    have H:=plate_rayleigh_translation_mem (-b) (plate_translatedDomain_measurable hΩ) hq
    have E:plateTranslatedDomain (-b) (plateTranslatedDomain b Ω)=Ω:=by
      ext x
      change x+(-b)+b∈Ω ↔ x∈Ω
      rw [add_assoc,neg_add_cancel,add_zero]
    rwa [E] at H
  · intro q hq
    exact plate_rayleigh_translation_mem b hΩ hq

/-- Full iff rigidity for arbitrary radius, with the sole explicit
first-frequency free-shear premise. Both directions are stated using
the actual weak-H² variational infimum and physical radius. -/
theorem actual_free_plate_radius_iff_single_spectral_input
    (d:ℕ)(hd:2≤d){a σ τ:ℝ}(ha:0<a)
    (hτ:0<τ)(hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1)
    (hShear:explicitBallShearResidual d (actualBallFrequency d σ (a^2*τ)) (a^2*τ) σ=0)
    (Ω:Set (Fin d→ℝ))(hΩ:Ω=interior (closure Ω))
    (hbounded:Bornology.IsBounded Ω)(hnonempty:Ω.Nonempty)
    (hVol:volume Ω=volume (actualRadiusBall d a)):
    plateFirstRayleigh Ω σ τ≤plateFirstRayleigh (actualRadiusBall d a) σ τ ∧
      (plateFirstRayleigh Ω σ τ=plateFirstRayleigh (actualRadiusBall d a) σ τ ↔
        ∃y,Ω=actualCenteredRadiusBall a y):=by
  have H:=actual_free_plate_arbitrary_radius_single_spectral_input d hd ha hτ hσlo hσhi hShear Ω hΩ hbounded hnonempty hVol
  refine ⟨H.1,H.2,?_⟩
  rintro ⟨y,hy⟩
  have hm:MeasurableSet Ω:=(show IsOpen Ω from by rw [hΩ];exact isOpen_interior).measurableSet
  have E:plateTranslatedDomain y Ω=actualRadiusBall d a:=by
    rw [hy]
    ext x
    change actualRadius (x+y-y)<a ↔ actualRadius x<a
    rw [add_sub_cancel_right]
  have H':=plate_firstRayleigh_translation y hm σ τ
  rw [E] at H'
  exact H'.symm

#print axioms plate_firstRayleigh_translation
#print axioms actual_free_plate_radius_iff_single_spectral_input
end
end ChasmanFreePlate
