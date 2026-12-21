import SteklovActualPackedRoofSpan
import SteklovActualDiameterReflection
import SteklovActualClassicalCap

/-!
Both true boundary families, reflected in the diameter axis only for
the lower construction. Their actual closed supports are separated by
the body's own midline; the assembled rank and strict form are on the
original body, not the reflected model or a flattened comparison form.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators NNReal
namespace SharpSteklov
namespace DiameterAlignedBody

theorem actual_mirrored_maximum_width_eq (K : DiameterAlignedBody) :
    K.actualMirroredBody.actualMaximumWidth=K.actualMaximumWidth := by
  obtain ⟨x,hx,he,_,_⟩ := K.actualMaximumWidth_attained
  obtain ⟨y,hy,hf,_,_⟩ := K.actualMirroredBody.actualMaximumWidth_attained
  apply le_antisymm
  · rw [hf,K.actual_mirrored_width_eq hy]
    exact K.width_le_actualMaximumWidth hy
  · rw [he,← K.actual_mirrored_width_eq hx]
    exact K.actualMirroredBody.width_le_actualMaximumWidth hx

theorem actual_mirrored_clipped_midline_eq (K : DiameterAlignedBody) (x : ℝ) :
    K.actualMirroredBody.actualClippedMidline x = -K.actualClippedMidline x := by
  let p := collarClamp goodCollarTrim (1-goodCollarTrim) x
  have hp : p ∈ Icc (0:ℝ) 1 := by
    have hT : goodCollarTrim ≤ 1-goodCollarTrim := by norm_num [goodCollarTrim]
    have hm : p ∈ Icc goodCollarTrim (1-goodCollarTrim) :=
      ⟨le_min hT (le_max_left _ _),min_le_left _ _⟩
    exact ⟨(by norm_num [goodCollarTrim] : (0:ℝ)≤goodCollarTrim).trans hm.1,
      hm.2.trans (by norm_num [goodCollarTrim])⟩
  change (K.actualMirroredBody.roof p+K.actualMirroredBody.floor p)/2 =
    -((K.roof p+K.floor p)/2)
  rw [K.actual_mirrored_roof_eq hp,K.actual_mirrored_floor_eq hp]
  ring

def actualDiameterMirrorFunctionLinear : (Plane → ℝ) →ₗ[ℝ] (Plane → ℝ) where
  toFun u := u ∘ actualDiameterMirror
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem actualDiameterMirrorFunctionLinear_injective :
    Function.Injective actualDiameterMirrorFunctionLinear := by
  intro u v he
  funext z
  have e : u (actualDiameterMirror (actualDiameterMirror z)) =
      v (actualDiameterMirror (actualDiameterMirror z)) :=
    congrFun he (actualDiameterMirror z)
  rwa [actualDiameterMirror_apply_apply] at e

theorem actual_lower_packed_negative_span (K : DiameterAlignedBody) {H₀ t : ℝ}
    (hH : 0<H₀) (hWide : H₀≤K.actualMaximumWidth) (ht : 0<t)
    (hT : 0≤t/(27/25)-1/(2*actualCommonCollarHalfDepth H₀)) :
    let C := (t/(27/25)-1/(2*actualCommonCollarHalfDepth H₀))/Real.pi
    ∃ W : Submodule ℝ (Plane → ℝ),FiniteDimensional ℝ W ∧
      (3/4)*C-(goodCollarCellCount:ℝ)≤(Module.finrank ℝ W:ℝ) ∧
      (∀ u∈W,EuclideanWeakH1 (interior K.carrier) u ∧ ∃ L,LipschitzWith L u) ∧
      (∀ u∈W,u≠0 → K.actualSteklovProbeForm t u<0) ∧
      (∀ u∈W,u≠0 → ¬ u =ᵐ[(volume:Measure Plane).restrict (interior K.carrier)] (fun _ => 0)) ∧
      (∀ u∈W,∀ z∈K.carrier,z∉K.actualLowerCollarSupport H₀ → u z=0) := by
  have hWideM : H₀≤K.actualMirroredBody.actualMaximumWidth := by
    simpa only [K.actual_mirrored_maximum_width_eq] using hWide
  obtain ⟨V,hFin,hDim,hA,hNeg,hQ,hSup⟩ := K.actualMirroredBody.actual_roof_packed_negative_span hH hWideM ht hT
  letI : FiniteDimensional ℝ V := hFin
  let F := actualDiameterMirrorFunctionLinear.comp V.subtype
  have hFi : Function.Injective F := actualDiameterMirrorFunctionLinear_injective.comp Subtype.val_injective
  have hF (v : V) : ∃ L,LipschitzWith L (F v) := by
    obtain ⟨L,hL⟩ := (hA v v.property).2
    have hM : LipschitzWith 1 actualDiameterMirror := actualDiameterMirror.isometry.lipschitz
    exact ⟨L*1,hL.comp hM⟩
  have hBody (z : Plane) (hz : z∈K.carrier) : actualDiameterMirror z ∈ K.actualMirroredBody.carrier :=
    mem_image_of_mem actualDiameterMirror hz
  refine ⟨LinearMap.range F,inferInstance,?_,?_,?_,?_,?_⟩
  · rwa [LinearMap.finrank_range_of_inj hFi]
  · rintro _ ⟨v,rfl⟩
    obtain ⟨L,hL⟩ := hF v
    exact ⟨actual_euclidean_weakH1_of_compact_Lipschitz K.compact isOpen_interior interior_subset
      hL.lipschitzOnWith,⟨L,hL⟩⟩
  · rintro _ ⟨v,rfl⟩ hn
    have hv : (v:Plane → ℝ)≠0 := fun e => hn (by rw [show v=0 from Subtype.ext e,map_zero])
    change K.actualSteklovProbeForm t ((v:Plane → ℝ) ∘ actualDiameterMirror)<0
    rw [K.actual_mirror_true_body_form]
    exact hNeg v v.property hv
  · rintro _ ⟨v,rfl⟩ hn hAE
    have hv : (v:Plane → ℝ)≠0 := fun e => hn (by rw [show v=0 from Subtype.ext e,map_zero])
    obtain ⟨L,hL⟩ := hF v
    have hZ := K.continuous_body_eq_of_ae_interior hL.continuous.continuousOn continuousOn_const hAE
    apply hQ v v.property hv
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) isOpen_interior.measurableSet] with z hz
    obtain ⟨w,hw,rfl⟩ := (show z∈K.actualMirroredBody.carrier from interior_subset hz)
    exact hZ hw
  · rintro _ ⟨v,rfl⟩ z hz hZ
    change (v:Plane → ℝ) (actualDiameterMirror z)=0
    refine hSup v v.property (actualDiameterMirror z) (hBody z hz) ?_
    intro hm
    apply hZ
    have hX : euclideanX (actualDiameterMirror z)=euclideanX z := rfl
    have hY : euclideanY (actualDiameterMirror z)= -euclideanY z := rfl
    change K.actualMirroredBody.actualClippedMidline (euclideanX (actualDiameterMirror z))+
      actualCommonCollarGuard H₀/4≤euclideanY (actualDiameterMirror z) at hm
    rw [hX,hY,K.actual_mirrored_clipped_midline_eq] at hm
    change euclideanY z≤K.actualClippedMidline (euclideanX z)-actualCommonCollarGuard H₀/4
    linarith only [hm]

theorem actual_both_packed_collars_negative_span (K : DiameterAlignedBody) {H₀ t : ℝ}
    (hH : 0<H₀) (hWide : H₀≤K.actualMaximumWidth) (ht : 0<t)
    (hT : 0≤t/(27/25)-1/(2*actualCommonCollarHalfDepth H₀)) :
    let C := (t/(27/25)-1/(2*actualCommonCollarHalfDepth H₀))/Real.pi
    ∃ W : Submodule ℝ (Plane → ℝ),FiniteDimensional ℝ W ∧
      (3/2)*C-2*(goodCollarCellCount:ℝ)≤(Module.finrank ℝ W:ℝ) ∧
      (∀ u∈W,EuclideanWeakH1 (interior K.carrier) u ∧ ∃ L,LipschitzWith L u) ∧
      (∀ u∈W,u≠0 → K.actualSteklovProbeForm t u<0) ∧
      (∀ u∈W,u≠0 → ¬ u =ᵐ[(volume:Measure Plane).restrict (interior K.carrier)] (fun _ => 0)) := by
  classical
  obtain ⟨Vu,hFu,hDimU,hAu,hNu,hQu,hSu⟩ := K.actual_roof_packed_negative_span hH hWide ht hT
  obtain ⟨Vl,hFl,hDimL,hAl,hNl,hQl,hSl⟩ := K.actual_lower_packed_negative_span hH hWide ht hT
  let V (i : Fin 2) := if i=0 then Vu else Vl
  let S (i : Fin 2) := if i=0 then K.actualUpperCollarSupport H₀ else K.actualLowerCollarSupport H₀
  have hC (i : Fin 2) : IsClosed (S i) := by
    fin_cases i
    · simpa [S] using K.actualUpperCollarSupport_closed H₀
    · simpa [S] using K.actualLowerCollarSupport_closed H₀
  have hD : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [S] using K.actualUpperLowerCollarSupport_disjoint hH
    · simpa [S] using (K.actualUpperLowerCollarSupport_disjoint hH).symm
    · exact (hij rfl).elim
  have hFin (i : Fin 2) : FiniteDimensional ℝ (V i) := by
    fin_cases i
    · simpa [V] using hFu
    · simpa [V] using hFl
  have hA (i : Fin 2) (u : Plane → ℝ) (hu : u∈V i) :
      EuclideanWeakH1 (interior K.carrier) u ∧ (∃ L,LipschitzWith L u) ∧
      (∀ z∈K.carrier,z∉S i → u z=0) := by
    fin_cases i
    · have hU : u∈Vu := by simpa [V] using hu
      exact ⟨(hAu u hU).1,(hAu u hU).2,by simpa [S] using hSu u hU⟩
    · have hL : u∈Vl := by simpa [V] using hu
      exact ⟨(hAl u hL).1,(hAl u hL).2,by simpa [S] using hSl u hL⟩
  have hN (i : Fin 2) (u : Plane → ℝ) (hu : u∈V i) (e : u≠0) : K.actualSteklovProbeForm t u<0 := by
    fin_cases i
    · exact hNu u (by simpa [V] using hu) e
    · exact hNl u (by simpa [V] using hu) e
  have hQ (i : Fin 2) (u : Plane → ℝ) (hu : u∈V i) (e : u≠0) :
      ¬ u =ᵐ[(volume:Measure Plane).restrict (interior K.carrier)] (fun _ => 0) := by
    fin_cases i
    · exact hQu u (by simpa [V] using hu) e
    · exact hQl u (by simpa [V] using hu) e
  obtain ⟨W,hWF,hWD,hWA,hWN,hWQ,_⟩ := K.actual_closed_disjoint_collar_spaces_assemble t S V hC hD hFin hA hN hQ
  have hEq : Module.finrank ℝ W = Module.finrank ℝ Vu + Module.finrank ℝ Vl := by
    simpa [Fin.sum_univ_two,V] using hWD
  refine ⟨W,hWF,?_,hWA,hWN,hWQ⟩
  rw [hEq,Nat.cast_add]
  linarith only [hDimU,hDimL]

#print axioms actual_both_packed_collars_negative_span
end DiameterAlignedBody
end SharpSteklov
