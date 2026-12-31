import SteklovParametricPacking
noncomputable section
open Set
open scoped NNReal
namespace SharpSteklov
namespace SteklovWindowMesh
set_option maxHeartbeats 3000000
theorem fitted_window (C : SteklovWindowMesh) (K : DiameterAlignedBody) {H₀ : ℝ} (hH : 0<H₀)
    (hWide : H₀≤K.actualMaximumWidth) {i : ℕ} (hi : i ∈ C.good K.roof) :
    let p := C.left i
    let q := C.right i
    let s := C.centerSlope K.roof i
    let a := actualGraphLongitudinal K.roof s p
    let d := actualGraphLongitudinal K.roof s q
    let h := C.depth H₀
    let R := actualCollarFrame s
    ∃ c : ℝ → ℝ, a<d ∧ LipschitzWith (2*C.η).toNNReal c ∧
      (actualCollarInterior a d h c ⊆ (fun z => R z) '' interior K.carrier) ∧
      (actualCollarTop a d h c ⊆ (fun z => R z) '' frontier K.carrier) ∧
      (∀ z ∈ (fun z => R z) '' K.carrier,
        euclideanX z ∈ Ioo a d → euclideanY z-c (euclideanX z)≤h) ∧
      (∀ z : Plane,euclideanX (R z) ∈ Ioo a d →
        euclideanY (R z)-c (euclideanX (R z)) ∈ Ioc (-h) h →
        z ∈ C.buffer K H₀ i) := by
  let l := C.grid (i+1)
  let r := C.grid (i+2)
  let p := C.left i
  let q := C.right i
  let s := C.centerSlope K.roof i
  let h := C.depth H₀
  let b := C.guard H₀
  have hN : i<C.m := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hlT : l ∈ Icc C.e (1-C.e) := C.grid_trim (by omega)
  have hrT : r ∈ Icc C.e (1-C.e) := C.grid_trim (by omega)
  have ht : 0<C.e := C.epos
  have hl : 0<l := ht.trans_le hlT.1
  have hr : r<1 := by linarith only [hrT.2,ht]
  have hlr : l<r := C.grid_strict (by omega)
  have hTSub : Icc l r ⊆ Icc C.e (1-C.e) :=
    fun _ hx => ⟨hlT.1.trans hx.1,hx.2.trans hrT.2⟩
  have hDepthStep : h≤C.trim*C.step/4 := min_le_left _ _
  have hDepthWidth : h≤b/(64*(1+2/C.e)) := min_le_right _ _
  have hTrimStep:=mul_pos C.trimpos C.step_pos
  have hP : l+2*h≤p := by
    change l+2*h≤l+C.trim*C.step
    linarith only [hDepthStep,hTrimStep]
  have hQ : q≤r-2*h := by
    change r-C.trim*C.step≤r-2*h
    linarith only [hDepthStep,hTrimStep]
  obtain ⟨x,hx,hWidth0,hMax,hWideTrim,hLip,_⟩ := K.width_trimmed_positive_and_lip C.e ht
  obtain ⟨u,hu,hW,_,_⟩ := K.actualMaximumWidth_attained
  have hMX : K.actualMaximumWidth≤K.width x := by
    rw [hW]
    exact hMax u hu
  have hTwidth (y : ℝ) (hy : y ∈ Icc l r) : b≤K.width y := by
    have e := mul_le_mul_of_nonneg_left (hWide.trans hMX) ht.le
    exact e.trans (hWideTrim y (hTSub hy))
  have hBoundW : K.width x≤2 := by
    have hRoof := K.y_mem_unit (show planeCart x (K.roof x) ∈ K.carrier from K.roof_mem hx)
    have hFloor := K.y_mem_unit (show planeCart x (K.floor x) ∈ K.carrier from K.floor_mem hx)
    simp only [planeCart_y] at hRoof hFloor
    change K.roof x-K.floor x≤2
    linarith only [hRoof.2,hFloor.1]
  have hSlope : |s|≤2/C.e := by
    have H := hLip.dist_le_mul r hrT l hlT
    rw [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr hlr),
      Real.coe_toNNReal _ (div_nonneg hWidth0.le ht.le)] at H
    have He : s=collarSecant K.roof l r := rfl
    rw [He,collarSecant,abs_div,abs_of_pos (sub_pos.mpr hlr)]
    apply (div_le_iff₀ (sub_pos.mpr hlr)).2
    refine H.trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hlr.le))
    exact div_le_div_of_nonneg_right hBoundW ht.le
  let B:=1+2/C.e
  have hB : 0<B:=by dsimp [B];have:=C.epos;positivity
  have hNrm : Real.sqrt (1+s^2)≤B := by
    have hQ : 0≤2/C.e:=div_nonneg (by norm_num) C.epos.le
    have hSq : s^2≤(2/C.e)^2 := by
      have e := (sq_le_sq₀ (abs_nonneg s) hQ).2 hSlope
      rwa [sq_abs] at e
    have e : (1:ℝ)+s^2≤B^2 := by dsimp [B];nlinarith only [hSq,hQ]
    simpa only [Real.sqrt_sq_eq_abs,abs_of_pos hB] using Real.sqrt_le_sqrt e
  have hDep : (3/2)*Real.sqrt (1+s^2)*(2*h)<b/4 := by
    have hh:=C.depth_pos hH
    have hb:=C.guard_pos hH
    have H := (le_div_iff₀ (show 0<64*B by positivity)).mp hDepthWidth
    have e := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNrm (by norm_num : (0:ℝ)≤3/2)) (by positivity : 0≤2*h)
    nlinarith only [e,H,hb]
  obtain ⟨c,hA,hLipC,hFit,hTop,hRoof,hSupport⟩ :=
    K.actual_roof_fitted_collar_window_with_support (s := s) (η := C.η) hl hr hP hQ
      (C.shrunk i).1 (C.depth_pos hH)
      C.ηpos.le (C.ηsmall.trans (by norm_num)) hTwidth hDep
      (fun x hx y hy hxy => C.all_secants K.roof_concave hi hx hy hxy)
  refine ⟨c,hA,hLipC,hFit,hTop,hRoof,?_⟩
  intro z hZX hZY
  obtain ⟨hXZ,hYZ⟩ := hSupport z hZX hZY
  have hShell : euclideanX z ∈ Icc (l+C.trim*C.step/2) (r-C.trim*C.step/2) := by
    change l+C.trim*C.step-2*h≤euclideanX z ∧ euclideanX z≤r-C.trim*C.step+2*h at hXZ
    exact ⟨by linarith only [hXZ.1,hDepthStep],by linarith only [hXZ.2,hDepthStep]⟩
  have hClip : euclideanX z ∈ Icc C.e (1-C.e) :=
    hTSub ⟨by linarith only [hShell.1,hTrimStep],by linarith only [hShell.2,hTrimStep]⟩
  refine ⟨hShell,?_⟩
  change C.midline K (euclideanX z)+b/4≤euclideanY z
  rwa [C.midline_eq K hClip]

#print axioms SteklovWindowMesh.fitted_window
end SteklovWindowMesh
end SharpSteklov
