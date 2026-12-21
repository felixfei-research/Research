import SteklovActualGoodCollarWindows
import SteklovActualUniformFittedWindow
import SteklovActualThinMaxArea

/-!
Uniform collars in the actual normalized convex roof, with real closed
support buffers and no sharing of artificial cuts. The depth depends
only on a strictly positive width lower bound and the fixed mesh, not
on the spectral threshold or on the particular body.
-/
noncomputable section
open Set
open scoped NNReal
namespace SharpSteklov

abbrev goodCollarGrid := collarGridPoint goodCollarTrim goodCollarCellCount

def actualCommonCollarGuard (H₀ : ℝ) : ℝ := goodCollarTrim*H₀

def actualCommonCollarHalfDepth (H₀ : ℝ) : ℝ :=
  min (goodCollarStep/64) (actualCommonCollarGuard H₀/8192)

theorem actualCommonCollarGuard_positive {H₀ : ℝ} (hH : 0<H₀) :
    0<actualCommonCollarGuard H₀ :=
  mul_pos (by norm_num [goodCollarTrim]) hH

theorem actualCommonCollarHalfDepth_positive {H₀ : ℝ} (hH : 0<H₀) :
    0<actualCommonCollarHalfDepth H₀ :=
  lt_min (div_pos (by norm_num [goodCollarStep,goodCollarTrim,goodCollarCellCount]) (by norm_num))
    (div_pos (actualCommonCollarGuard_positive hH) (by norm_num))

private theorem packing_step_pos : 0<goodCollarStep := by
  norm_num [goodCollarStep,goodCollarTrim,goodCollarCellCount]

private theorem packing_grid_strict : StrictMono goodCollarGrid := by
  intro i j hij
  change goodCollarTrim+(i:ℝ)*goodCollarStep < goodCollarTrim+(j:ℝ)*goodCollarStep
  have h' : (i:ℝ)<j := by exact_mod_cast hij
  exact add_lt_add_left (mul_lt_mul_of_pos_right h' packing_step_pos) _

private theorem packing_grid_trim {i : ℕ} (hi : i≤goodCollarCellCount+2) :
    goodCollarGrid i ∈ Icc goodCollarTrim (1-goodCollarTrim) := by
  have hi' : (i:ℝ)≤(goodCollarCellCount:ℝ)+2 := by exact_mod_cast hi
  have h := mul_le_mul_of_nonneg_right hi' packing_step_pos.le
  have hE : ((goodCollarCellCount:ℝ)+2)*goodCollarStep=1-2*goodCollarTrim := by
    unfold goodCollarStep
    field_simp
  rw [hE] at h
  change goodCollarTrim≤goodCollarTrim+(i:ℝ)*goodCollarStep ∧
    goodCollarTrim+(i:ℝ)*goodCollarStep≤1-goodCollarTrim
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) packing_step_pos.le),?_⟩
  linarith only [h]

namespace DiameterAlignedBody

def actualClippedMidline (K : DiameterAlignedBody) (x : ℝ) : ℝ :=
  let p := collarClamp goodCollarTrim (1-goodCollarTrim) x
  (K.roof p+K.floor p)/2

theorem actualClippedMidline_eq (K : DiameterAlignedBody)
    {x : ℝ} (hx : x ∈ Icc goodCollarTrim (1-goodCollarTrim)) :
    K.actualClippedMidline x=(K.roof x+K.floor x)/2 := by
  simp only [actualClippedMidline,collarClamp_eq_of_mem hx]

theorem actualClippedMidline_continuous (K : DiameterAlignedBody) :
    Continuous K.actualClippedMidline := by
  let p := collarClamp goodCollarTrim (1-goodCollarTrim)
  have hp : LipschitzWith 1 p := (LipschitzWith.id.const_max _).const_min _
  have hI : goodCollarTrim ≤ 1-goodCollarTrim := by norm_num [goodCollarTrim]
  have hpM : MapsTo p univ (Icc goodCollarTrim (1-goodCollarTrim)) := by
    intro x _
    exact ⟨le_min hI (le_max_left _ _),min_le_left _ _⟩
  have hLipX : ∀ x ∈ Icc goodCollarTrim (1-goodCollarTrim),x ∈ Ioo (0:ℝ) 1 := by
    intro x hx
    exact ⟨(by norm_num [goodCollarTrim] : 0<goodCollarTrim).trans_le hx.1,
      hx.2.trans_lt (by norm_num [goodCollarTrim])⟩
  have hR : ContinuousOn K.roof (Icc goodCollarTrim (1-goodCollarTrim)) :=
    fun x hx => (K.roof_continuousAt_central (hLipX x hx)).continuousWithinAt
  have hF : ContinuousOn K.floor (Icc goodCollarTrim (1-goodCollarTrim)) :=
    fun x hx => (K.floor_continuousAt_central (hLipX x hx)).continuousWithinAt
  have e : Continuous (K.roof ∘ p) :=
    continuousOn_univ.mp (hR.comp hp.continuous.continuousOn hpM)
  have f : Continuous (K.floor ∘ p) :=
    continuousOn_univ.mp (hF.comp hp.continuous.continuousOn hpM)
  exact (e.add f).div_const 2

def actualUpperCollarSupport (K : DiameterAlignedBody) (H₀ : ℝ) : Set Plane :=
  {z | K.actualClippedMidline (euclideanX z)+actualCommonCollarGuard H₀/4≤euclideanY z}

def actualLowerCollarSupport (K : DiameterAlignedBody) (H₀ : ℝ) : Set Plane :=
  {z | euclideanY z≤K.actualClippedMidline (euclideanX z)-actualCommonCollarGuard H₀/4}

def actualRoofWindowBuffer (K : DiameterAlignedBody) (H₀ : ℝ) (i : ℕ) : Set Plane :=
  (euclideanX ⁻¹' Icc (goodCollarGrid (i+1)+goodCollarStep/32)
    (goodCollarGrid (i+2)-goodCollarStep/32)) ∩ K.actualUpperCollarSupport H₀

theorem actualUpperCollarSupport_closed (K : DiameterAlignedBody) (H₀ : ℝ) :
    IsClosed (K.actualUpperCollarSupport H₀) :=
  isClosed_le ((K.actualClippedMidline_continuous.comp euclideanX_lipschitz.continuous).add
    continuous_const) euclideanY_lipschitz.continuous

theorem actualLowerCollarSupport_closed (K : DiameterAlignedBody) (H₀ : ℝ) :
    IsClosed (K.actualLowerCollarSupport H₀) :=
  isClosed_le euclideanY_lipschitz.continuous
    ((K.actualClippedMidline_continuous.comp euclideanX_lipschitz.continuous).sub continuous_const)

theorem actualUpperLowerCollarSupport_disjoint (K : DiameterAlignedBody) {H₀ : ℝ} (hH : 0<H₀) :
    Disjoint (K.actualUpperCollarSupport H₀) (K.actualLowerCollarSupport H₀) := by
  rw [Set.disjoint_left]
  intro z hz hZ
  change K.actualClippedMidline (euclideanX z)+actualCommonCollarGuard H₀/4≤euclideanY z at hz
  change euclideanY z≤K.actualClippedMidline (euclideanX z)-actualCommonCollarGuard H₀/4 at hZ
  linarith only [hz,hZ,actualCommonCollarGuard_positive hH]

theorem actualRoofWindowBuffer_closed (K : DiameterAlignedBody) (H₀ : ℝ) (i : ℕ) :
    IsClosed (K.actualRoofWindowBuffer H₀ i) :=
  (isClosed_Icc.preimage euclideanX_lipschitz.continuous).inter
    (K.actualUpperCollarSupport_closed H₀)

theorem actualRoofWindowBuffer_pairwise (K : DiameterAlignedBody) (H₀ : ℝ) :
    Pairwise fun i j => Disjoint (K.actualRoofWindowBuffer H₀ i) (K.actualRoofWindowBuffer H₀ j) := by
  have hOrdered {i j : ℕ} (h : i<j) :
      Disjoint (K.actualRoofWindowBuffer H₀ i) (K.actualRoofWindowBuffer H₀ j) := by
    rw [Set.disjoint_left]
    intro z hz hw
    have hx : euclideanX z ≤ goodCollarGrid (i+2)-goodCollarStep/32 := hz.1.2
    have hy : goodCollarGrid (j+1)+goodCollarStep/32 ≤ euclideanX z := hw.1.1
    have hGrid := packing_grid_strict.monotone (show i+2≤j+1 by omega)
    linarith only [hx,hy,hGrid,packing_step_pos]
  intro i j hij
  rcases lt_or_gt_of_ne hij with e|e
  · exact hOrdered e
  · exact (hOrdered e).symm

theorem actual_uniform_fitted_roof_window (K : DiameterAlignedBody) {H₀ : ℝ} (hH : 0<H₀)
    (hWide : H₀≤K.actualMaximumWidth) {i : ℕ} (hi : i ∈ goodCollarWindows K.roof) :
    let p := goodCollarLeft i
    let q := goodCollarRight i
    let s := goodCollarCenterSlope K.roof i
    let a := actualGraphLongitudinal K.roof s p
    let d := actualGraphLongitudinal K.roof s q
    let h := actualCommonCollarHalfDepth H₀
    let R := actualCollarFrame s
    ∃ c : ℝ → ℝ, a<d ∧ LipschitzWith (2*goodCollarSlopeWidth).toNNReal c ∧
      (actualCollarInterior a d h c ⊆ (fun z => R z) '' interior K.carrier) ∧
      (actualCollarTop a d h c ⊆ (fun z => R z) '' frontier K.carrier) ∧
      (∀ z ∈ (fun z => R z) '' K.carrier,
        euclideanX z ∈ Ioo a d → euclideanY z-c (euclideanX z)≤h) ∧
      (∀ z : Plane,euclideanX (R z) ∈ Ioo a d →
        euclideanY (R z)-c (euclideanX (R z)) ∈ Ioc (-h) h →
        z ∈ K.actualRoofWindowBuffer H₀ i) := by
  let l := goodCollarGrid (i+1)
  let r := goodCollarGrid (i+2)
  let p := goodCollarLeft i
  let q := goodCollarRight i
  let s := goodCollarCenterSlope K.roof i
  let h := actualCommonCollarHalfDepth H₀
  let b := actualCommonCollarGuard H₀
  have hN : i<goodCollarCellCount := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hlT : l ∈ Icc goodCollarTrim (1-goodCollarTrim) := packing_grid_trim (by omega)
  have hrT : r ∈ Icc goodCollarTrim (1-goodCollarTrim) := packing_grid_trim (by omega)
  have ht : 0<goodCollarTrim := by norm_num [goodCollarTrim]
  have hl : 0<l := ht.trans_le hlT.1
  have hr : r<1 := by linarith only [hrT.2,ht]
  have hlr : l<r := packing_grid_strict (by omega)
  have hTSub : Icc l r ⊆ Icc goodCollarTrim (1-goodCollarTrim) :=
    fun _ hx => ⟨hlT.1.trans hx.1,hx.2.trans hrT.2⟩
  have hDepthStep : h≤goodCollarStep/64 := min_le_left _ _
  have hDepthWidth : h≤b/8192 := min_le_right _ _
  have hP : l+2*h≤p := by
    change l+2*h≤l+goodCollarStep/16
    linarith only [hDepthStep,packing_step_pos]
  have hQ : q≤r-2*h := by
    change r-goodCollarStep/16≤r-2*h
    linarith only [hDepthStep,packing_step_pos]
  obtain ⟨x,hx,hWidth0,hMax,hWideTrim,hLip,_⟩ := K.width_trimmed_positive_and_lip goodCollarTrim ht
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
  have hSlope : |s|≤200 := by
    have H := hLip.dist_le_mul r hrT l hlT
    rw [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr hlr),
      Real.coe_toNNReal _ (div_nonneg hWidth0.le ht.le)] at H
    have He : s=collarSecant K.roof l r := rfl
    rw [He,collarSecant,abs_div,abs_of_pos (sub_pos.mpr hlr)]
    apply (div_le_iff₀ (sub_pos.mpr hlr)).2
    refine H.trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hlr.le))
    apply (div_le_iff₀ ht).2
    norm_num [goodCollarTrim]
    exact hBoundW
  have hNrm : Real.sqrt (1+s^2)≤201 := by
    have hSq : s^2≤200^2 := by
      have e := (sq_le_sq₀ (abs_nonneg s) (by norm_num : (0:ℝ)≤200)).2 hSlope
      rwa [sq_abs] at e
    have e : (1:ℝ)+s^2≤201^2 := by nlinarith only [hSq]
    simpa only [Real.sqrt_sq_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<201)] using Real.sqrt_le_sqrt e
  have hDep : (3/2)*Real.sqrt (1+s^2)*(2*h)<b/4 := by
    have hh := actualCommonCollarHalfDepth_positive hH
    have hb := actualCommonCollarGuard_positive hH
    have e := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNrm (by norm_num : (0:ℝ)≤3/2)) (by positivity : 0≤2*h)
    linarith only [e,hDepthWidth,hb]
  obtain ⟨c,hA,hLipC,hFit,hTop,hRoof,hSupport⟩ :=
    K.actual_roof_fitted_collar_window_with_support (s := s) (η := goodCollarSlopeWidth) hl hr hP hQ
      (goodCollarWindow_strict_and_shrunk i).1 (actualCommonCollarHalfDepth_positive hH)
      (by norm_num [goodCollarSlopeWidth]) (by norm_num [goodCollarSlopeWidth]) hTwidth hDep
      (fun x hx y hy hxy => goodCollarWindow_all_secants K.roof_concave hi hx hy hxy)
  refine ⟨c,hA,hLipC,hFit,hTop,hRoof,?_⟩
  intro z hZX hZY
  obtain ⟨hXZ,hYZ⟩ := hSupport z hZX hZY
  have hShell : euclideanX z ∈ Icc (l+goodCollarStep/32) (r-goodCollarStep/32) := by
    change l+goodCollarStep/16-2*h≤euclideanX z ∧ euclideanX z≤r-goodCollarStep/16+2*h at hXZ
    exact ⟨by linarith only [hXZ.1,hDepthStep],by linarith only [hXZ.2,hDepthStep]⟩
  have hClip : euclideanX z ∈ Icc goodCollarTrim (1-goodCollarTrim) :=
    hTSub ⟨by linarith only [hShell.1,packing_step_pos],by linarith only [hShell.2,packing_step_pos]⟩
  refine ⟨hShell,?_⟩
  change K.actualClippedMidline (euclideanX z)+b/4≤euclideanY z
  rwa [K.actualClippedMidline_eq hClip]

#print axioms actualRoofWindowBuffer_pairwise
#print axioms actual_uniform_fitted_roof_window
end DiameterAlignedBody
end SharpSteklov
