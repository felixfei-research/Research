import SteklovParametricRoofSpan
import SteklovActualPackedCollars
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
namespace SharpSteklov
namespace SteklovWindowMesh
set_option maxHeartbeats 3000000
theorem mirrored_midline (C : SteklovWindowMesh) (K : DiameterAlignedBody) (x : ℝ) :
    C.midline K.actualMirroredBody x = -C.midline K x := by
  let p := collarClamp C.e (1-C.e) x
  have hp : p ∈ Icc (0:ℝ) 1 := by
    have hT : C.e ≤ 1-C.e := by linarith [C.esmall,C.epos]
    have hm : p ∈ Icc C.e (1-C.e) :=
      ⟨le_min hT (le_max_left _ _),min_le_left _ _⟩
    exact ⟨(by linarith [C.esmall,C.epos] : (0:ℝ)≤C.e).trans hm.1,
      hm.2.trans (by linarith [C.esmall,C.epos])⟩
  change (K.actualMirroredBody.roof p+K.actualMirroredBody.floor p)/2 =
    -((K.roof p+K.floor p)/2)
  rw [K.actual_mirrored_roof_eq hp,K.actual_mirrored_floor_eq hp]
  ring

theorem lower_span (C : SteklovWindowMesh) (K : DiameterAlignedBody) {H₀ t : ℝ}
    (hH : 0<H₀) (hWide : H₀≤K.actualMaximumWidth) (ht : 0<t)
    (hT : 0≤t/((1+8*C.η))-1/(2*C.depth H₀)) :
    let A := (t/((1+8*C.η))-1/(2*C.depth H₀))/Real.pi
    ∃ W : Submodule ℝ (Plane → ℝ),FiniteDimensional ℝ W ∧
      (∑ i ∈ C.good K.actualMirroredBody.roof,C.rotatedLength K.actualMirroredBody.roof i)*A-(C.m:ℝ)≤(Module.finrank ℝ W:ℝ) ∧
      (∀ u∈W,EuclideanWeakH1 (interior K.carrier) u ∧ ∃ L,LipschitzWith L u) ∧
      (∀ u∈W,u≠0 → K.actualSteklovProbeForm t u<0) ∧
      (∀ u∈W,u≠0 → ¬ u =ᵐ[(volume:Measure Plane).restrict (interior K.carrier)] (fun _ => 0)) ∧
      (∀ u∈W,∀ z∈K.carrier,z∉C.lower K H₀ → u z=0) := by
  have hWideM : H₀≤K.actualMirroredBody.actualMaximumWidth := by
    simpa only [K.actual_mirrored_maximum_width_eq] using hWide
  obtain ⟨V,hFin,hDim,hA,hNeg,hQ,hSup⟩ := C.roof_span K.actualMirroredBody hH hWideM ht hT
  letI : FiniteDimensional ℝ V := hFin
  let F := DiameterAlignedBody.actualDiameterMirrorFunctionLinear.comp V.subtype
  have hFi : Function.Injective F := DiameterAlignedBody.actualDiameterMirrorFunctionLinear_injective.comp Subtype.val_injective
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
    change C.midline K.actualMirroredBody (euclideanX (actualDiameterMirror z))+
      C.guard H₀/4≤euclideanY (actualDiameterMirror z) at hm
    rw [hX,hY,C.mirrored_midline K] at hm
    change euclideanY z≤C.midline K (euclideanX z)-C.guard H₀/4
    linarith only [hm]

theorem both_span (C : SteklovWindowMesh) (K : DiameterAlignedBody) {H₀ t : ℝ}
    (hH : 0<H₀) (hWide : H₀≤K.actualMaximumWidth) (ht : 0<t)
    (hT : 0≤t/((1+8*C.η))-1/(2*C.depth H₀)) :
    let A := (t/((1+8*C.η))-1/(2*C.depth H₀))/Real.pi
    ∃ W : Submodule ℝ (Plane → ℝ),FiniteDimensional ℝ W ∧
      ((∑ i ∈ C.good K.roof,C.rotatedLength K.roof i)+(∑ i ∈ C.good K.actualMirroredBody.roof,C.rotatedLength K.actualMirroredBody.roof i))*A-2*(C.m:ℝ)≤(Module.finrank ℝ W:ℝ) ∧
      (∀ u∈W,EuclideanWeakH1 (interior K.carrier) u ∧ ∃ L,LipschitzWith L u) ∧
      (∀ u∈W,u≠0 → K.actualSteklovProbeForm t u<0) ∧
      (∀ u∈W,u≠0 → ¬ u =ᵐ[(volume:Measure Plane).restrict (interior K.carrier)] (fun _ => 0)) := by
  classical
  obtain ⟨Vu,hFu,hDimU,hAu,hNu,hQu,hSu⟩ := C.roof_span K hH hWide ht hT
  obtain ⟨Vl,hFl,hDimL,hAl,hNl,hQl,hSl⟩ := C.lower_span K hH hWide ht hT
  let V (i : Fin 2) := if i=0 then Vu else Vl
  let S (i : Fin 2) := if i=0 then C.upper K H₀ else C.lower K H₀
  have hC (i : Fin 2) : IsClosed (S i) := by
    fin_cases i
    · simpa [S] using C.upper_closed K H₀
    · simpa [S] using C.lower_closed K H₀
  have hD : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [S] using C.upper_lower_disjoint K hH
    · simpa [S] using (C.upper_lower_disjoint K hH).symm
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
  nlinarith only [hDimU,hDimL]

#print axioms SteklovWindowMesh.both_span
end SteklovWindowMesh
end SharpSteklov
