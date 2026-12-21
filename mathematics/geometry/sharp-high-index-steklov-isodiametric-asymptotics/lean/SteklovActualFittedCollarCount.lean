import SteklovActualFittedCollarForm
import SteklovShiftedOneSidedCollar
import SteklovConvexThinChart

/-!
The actual full-body strictly negative finite-dimensional space
supported by one fitted one-sided collar, extending as a genuine global
Lipschitz/weak-H¹ probe. Dimension and nonzero in the true weak quotient
are obtained from its genuine top frontier, not supplied.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal ENNReal
namespace SharpSteklov

def actualClampedCollarLinear (l r h s : ℝ) (c : ℝ → ℝ) :
    PlanarTest →ₗ[ℝ] (Plane → ℝ) where
  toFun := actualClampedCollarTrial l r h s c
  map_add' u v := by
    funext z
    rfl
  map_smul' a u := by
    funext z
    rfl

namespace DiameterAlignedBody

theorem actual_fitted_one_sided_D_collar_count (K : DiameterAlignedBody)
    {l r h s η t : ℝ} (hlr : l < r) (hh : 0 < h) (hη : 0 ≤ η) (hη' : η ≤ 1/2) (ht : 0 < t)
    {c : ℝ → ℝ} (hc : LipschitzWith η.toNNReal c)
    (hFit : actualCollarInterior l r h c ⊆
      (fun z => actualCollarFrame s z) '' interior K.carrier)
    (hTop : actualCollarTop l r h c ⊆
      (fun z => actualCollarFrame s z) '' frontier K.carrier)
    (hRoof : ∀ z ∈ (fun z => actualCollarFrame s z) '' K.carrier,
      euclideanX z ∈ Ioo l r → euclideanY z-c (euclideanX z) ≤ h) :
    ∃ V : Submodule ℝ (Plane → ℝ), FiniteDimensional ℝ V ∧
      ((r-l)*(t/(1+4*η)-1/(2*h))/Real.pi-1 ≤ (Module.finrank ℝ V : ℝ)) ∧
      (∀ v ∈ V, EuclideanWeakH1 (interior K.carrier) v ∧ ∃ L, LipschitzWith L v) ∧
      (∀ v ∈ V, v ≠ 0 → K.actualSteklovProbeForm t v < 0) ∧
      (∀ v ∈ V, v ≠ 0 → ¬ v =ᵐ[(volume : Measure Plane).restrict (interior K.carrier)] (fun _ => 0)) ∧
      (∀ v ∈ V, ∀ z ∈ K.carrier, v z ≠ 0 →
        euclideanX (actualCollarFrame s z) ∈ Ioo l r ∧
          euclideanY (actualCollarFrame s z)-c (euclideanX (actualCollarFrame s z)) ∈ Ioc (-h) h) := by
  obtain ⟨W,hFin,hDim,hSm,hN,hT⟩ :=
    actual_shifted_one_sided_D_collar_count (t := t/(1+4*η)) hlr hh
  letI : FiniteDimensional ℝ W := hFin
  let R := actualCollarFrame s
  let F := (actualClampedCollarLinear l r h s c).comp W.subtype
  have hHit (u : W) (hu : (u : PlanarTest) ≠ 0) :
      ∃ z ∈ frontier K.carrier, F u z ≠ 0 := by
    obtain ⟨x,hx,hn⟩ := hT u u.property hu
    let p := planeCart x (c x+h)
    have hP : p ∈ actualCollarTop l r h c := ⟨x,hx,rfl⟩
    obtain ⟨z,hz,hEq⟩ := hTop hP
    have hz' : R.symm p = z := by
      rw [← hEq]
      exact R.symm_apply_apply z
    have hy : c x+h-c x ∈ Icc (-h) h := by
      rw [show c x+h-c x=h by ring]
      exact ⟨neg_le_self hh.le,le_rfl⟩
    refine ⟨z,hz,?_⟩
    intro he
    apply hn
    have hE := actual_clamped_collar_trial_value (s := s) (u := (u : PlanarTest)) hx hy
    change F u (R.symm p) = (u : PlanarTest) x (c x+h-c x) at hE
    rw [hz',he,show c x+h-c x=h by ring] at hE
    exact hE.symm
  have hInj : Function.Injective F := by
    intro u v h
    by_contra hnv
    have hD : (u-v : W) ≠ 0 := sub_ne_zero.mpr hnv
    have hDU : ((u-v : W) : PlanarTest) ≠ 0 := fun e => hD (Subtype.ext e)
    obtain ⟨z,hz,hNz⟩ := hHit (u-v) hDU
    have hf : F (u-v)=0 := by rw [map_sub,h,sub_self]
    exact hNz (congrFun hf z)
  have hGlobal (u : W) : ∃ L, LipschitzWith L (F u) :=
    actual_clamped_collar_trial_globally_lipschitz hlr.le hh.le hc.lipschitzOnWith ((hSm u u.property).1.of_le le_top)
  have hFroof : ∀ z ∈ (fun z => R z) '' interior K.carrier,
      euclideanX z ∈ Ioo l r → euclideanY z-c (euclideanX z) ≤ h := by
    intro z hz hx
    exact hRoof z (image_mono interior_subset hz) hx
  refine ⟨LinearMap.range F,inferInstance,?_,?_,?_,?_,?_⟩
  · rwa [LinearMap.finrank_range_of_inj hInj]
  · rintro _ ⟨u,rfl⟩
    obtain ⟨L,hL⟩ := hGlobal u
    exact ⟨actual_euclidean_weakH1_of_compact_Lipschitz K.compact isOpen_interior
      interior_subset hL.lipschitzOnWith,⟨L,hL⟩⟩
  · rintro _ ⟨u,rfl⟩ hn
    have hU : (u : PlanarTest) ≠ 0 := fun e => hn (by rw [show u=0 from Subtype.ext e,map_zero])
    obtain ⟨hSmooth,hEnds,hBottom⟩ := hSm u u.property
    exact K.actual_fitted_collar_trial_negative hlr.le hh hη hη' ht hc hFit hTop hFroof
      (hSmooth.of_le le_top) hEnds hBottom (hN u u.property hU)
  · rintro _ ⟨u,rfl⟩ hn hAE
    have hU : (u : PlanarTest) ≠ 0 := fun e => hn (by rw [show u=0 from Subtype.ext e,map_zero])
    obtain ⟨z,hz,hnz⟩ := hHit u hU
    obtain ⟨L,hL⟩ := hGlobal u
    have hEq := K.continuous_body_eq_of_ae_interior hL.continuous.continuousOn continuousOn_const hAE
    have hzK := frontier_subset_closure hz
    rw [K.compact.isClosed.closure_eq] at hzK
    exact hnz (hEq hzK)
  · rintro _ ⟨u,rfl⟩ z hz hn
    let x := euclideanX (R z)
    let y := euclideanY (R z)
    obtain ⟨_,hEnds,hBottom⟩ := hSm u u.property
    have hCoord : R.symm (planeCart x y)=z := by
      dsimp only [x,y]
      rw [planeCart_reconstruct,R.symm_apply_apply]
    have hNo (hCut : x ≤ l ∨ r ≤ x ∨ (x ∈ Icc l r ∧ y-c x ≤ -h)) : False := by
      have e := actual_clamped_collar_trial_zero_off_three_cut_faces (s := s)
        hlr.le hh.le hEnds hBottom hCut
      change F u (R.symm (planeCart x y))=0 at e
      rw [hCoord] at e
      exact hn e
    have hx : x ∈ Ioo l r := ⟨lt_of_not_ge (fun e => hNo (.inl e)),
      lt_of_not_ge (fun e => hNo (.inr (.inl e)))⟩
    have hy : -h<y-c x := lt_of_not_ge (fun e => hNo (.inr (.inr ⟨Ioo_subset_Icc_self hx,e⟩)))
    have ht : y-c x ≤ h := hRoof (R z) ⟨z,hz,rfl⟩ hx
    exact ⟨hx,hy,ht⟩

#print axioms actual_fitted_one_sided_D_collar_count
end DiameterAlignedBody
end SharpSteklov
