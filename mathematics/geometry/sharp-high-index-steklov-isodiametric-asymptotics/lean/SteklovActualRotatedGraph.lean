import SteklovActualCollarRotation
import SteklovDiameterBoundary

/-!
A literal rotated graph of an actual piece of the diameter roof,
with no differentiability at vertices. Its interval of projected
coordinates and its Lipschitz constant are constructed from the
actual concave secants. Physical points moved inwards along the
new vertical axis stay inside the body whenever the stated
original horizontal margin and positive thickness hold.
-/
noncomputable section
open Set MeasureTheory Metric
open scoped NNReal Topology
namespace SharpSteklov

abbrev actualGraphLongitudinal (f : ℝ → ℝ) (s x : ℝ) := collarLongitudinal s x (f x)
abbrev actualGraphVertical (f : ℝ → ℝ) (s x : ℝ) := collarVertical s x (f x)

private theorem actualFrame_planeCart (s x y : ℝ) :
    actualCollarFrame s (planeCart x y) =
      planeCart (collarLongitudinal s x y) (collarVertical s x y) := rfl

private theorem actualGraphLongitudinal_continuousOn {f : ℝ → ℝ} {I : Set ℝ}
    (hf : ContinuousOn f I) (s : ℝ) : ContinuousOn (actualGraphLongitudinal f s) I := by
  change ContinuousOn (fun x : ℝ => (x+s*f x)/Real.sqrt (1+s^2)) I
  exact (continuousOn_id.add (continuousOn_const.mul hf)).div_const _

theorem actual_roof_fragment_rotated_graph
    (K : DiameterAlignedBody) {l r s η : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hf : ContinuousOn K.roof (Icc l r))
    (hS : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x<y → |collarSecant K.roof x y-s| ≤ η) :
    let U := actualGraphLongitudinal K.roof s
    let a := U l
    let b := U r
    ∃ f : ℝ → ℝ, (0 < b-a) ∧ (1-η/2)*(r-l) ≤ b-a ∧
      LipschitzOnWith (2*η).toNNReal f (Icc a b) ∧
      (fun z => actualCollarFrame s z) '' (euclideanGraph K.roof '' Icc l r) =
        euclideanGraph f '' Icc a b ∧
      (euclideanGraph f '' Icc a b) ⊆ (fun z => actualCollarFrame s z) '' frontier K.carrier := by
  let U := actualGraphLongitudinal K.roof s
  let V := actualGraphVertical K.roof s
  let a := U l
  let b := U r
  let R := Real.sqrt (1+s^2)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR₁ : 1 ≤ R := by
    simpa only [R,Real.sqrt_one] using Real.sqrt_le_sqrt
      (le_add_of_nonneg_right (sq_nonneg s) : (1 : ℝ) ≤ 1+s^2)
  have hFactor : 0 < 1-η/2 := by linarith
  have hM : StrictMonoOn U (Icc l r) := by
    intro x hx y hy hxy
    apply sub_pos.mp
    have H := (actual_rotated_boundary_secant_controls hη hη₁ hxy (hS x hx y hy hxy)).1
    change (1-η/2)*R*(y-x) ≤ U y-U x at H
    exact (mul_pos (mul_pos hFactor hR) (sub_pos.mpr hxy)).trans_le H
  have ha : l ∈ Icc l r := ⟨le_rfl,hlr.le⟩
  have hb : r ∈ Icc l r := ⟨hlr.le,le_rfl⟩
  have hab : a < b := hM ha hb hlr
  have hUS : U '' Icc l r = Icc a b := by
    apply subset_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨hM.monotoneOn ha hx hx.1,hM.monotoneOn hx hb hx.2⟩
    · exact intermediate_value_Icc hlr.le (actualGraphLongitudinal_continuousOn hf s)
  let j := Function.invFunOn U (Icc l r)
  let f : ℝ → ℝ := fun x => V (j x)
  have hInv (x : ℝ) (hx : x ∈ Icc a b) : j x ∈ Icc l r ∧ U (j x)=x := by
    have hm : x ∈ U '' Icc l r := by rw [hUS]; exact hx
    exact Function.invFunOn_pos hm
  have hj (x : ℝ) (hx : x ∈ Icc l r) : j (U x) = x := by
    have hR : U x ∈ Icc a b := hUS ▸ mem_image_of_mem U hx
    exact hM.injOn (hInv (U x) hR).1 hx (hInv (U x) hR).2
  have hJL (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x<y) : j x<j y := by
    by_contra hn
    have H := hM.monotoneOn (hInv y hy).1 (hInv x hx).1 (le_of_not_gt hn)
    rw [(hInv y hy).2,(hInv x hx).2] at H
    exact (not_le_of_gt hxy) H
  have hOrdered (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x<y) :
      |f y-f x| ≤ (2*η)*(y-x) := by
    have H := (actual_rotated_boundary_secant_controls hη hη₁ (hJL x y hx hy hxy)
      (hS (j x) (hInv x hx).1 (j y) (hInv y hy).1 (hJL x y hx hy hxy))).2
    change |f y-f x| ≤ (2*η)*(U (j y)-U (j x)) at H
    rwa [(hInv y hy).2,(hInv x hx).2] at H
  have hLip : LipschitzOnWith (2*η).toNNReal f (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simp only [Real.dist_eq,Real.coe_toNNReal _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hη)]
    rcases lt_trichotomy x y with h|h|h
    · rw [abs_sub_comm (f x) (f y),abs_sub_comm x y,abs_of_pos (sub_pos.mpr h)]
      exact hOrdered x y hx hy h
    · subst y
      simp
    · rw [abs_of_pos (sub_pos.mpr h)]
      exact hOrdered y x hy hx h
  have hEq : (fun z => actualCollarFrame s z) '' (euclideanGraph K.roof '' Icc l r) =
        euclideanGraph f '' Icc a b := by
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      refine ⟨U x,hUS ▸ mem_image_of_mem U hx,?_⟩
      change planeCart (U x) (f (U x)) = actualCollarFrame s (planeCart x (K.roof x))
      rw [actualFrame_planeCart]
      have hx' : f (U x) = V x := congrArg V (hj x hx)
      rw [hx']
    · rintro ⟨x,hx,rfl⟩
      refine ⟨euclideanGraph K.roof (j x),⟨j x,(hInv x hx).1,rfl⟩,?_⟩
      change actualCollarFrame s (planeCart (j x) (K.roof (j x))) = planeCart x (f x)
      rw [actualFrame_planeCart]
      exact congrArg (fun u => planeCart u (f x)) (hInv x hx).2
  refine ⟨f,sub_pos.mpr hab,?_,hLip,hEq,?_⟩
  · have H := (actual_rotated_boundary_secant_controls hη hη₁ hlr (hS l ha r hb hlr)).1
    change (1-η/2)*R*(r-l) ≤ b-a at H
    exact (mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hR₁ hFactor.le)
      (sub_nonneg.mpr hlr.le)).trans H
  · rw [← hEq]
    apply image_mono
    rintro _ ⟨x,hx,rfl⟩
    exact K.roof_mem_actual_frontier ⟨hl.trans hx.1,hx.2.trans hr⟩

/-- Actual inward point in the original unit-diameter convex body:
joint secant accuracy, horizontal window margin, and true physical
layer thickness are enough. No assumption of a smooth boundary. -/
theorem actual_roof_collar_point_inside (K : DiameterAlignedBody)
    {l r s η x z : ℝ} (hl : 0 < l) (hr : r < 1)
    (hx : x ∈ Icc l r) (hz : 0 < z) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hS : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x<y → |collarSecant K.roof x y-s| ≤ η) :
    let R := Real.sqrt (1+s^2)
    let x' := x+s*z/R
    let y' := K.roof x-z/R
    x' ∈ Icc l r →
    ((1+s^2)+|s| * η)*z/R < K.width x' →
    planeCart x' y' ∈ interior K.carrier := by
  let R := Real.sqrt (1+s^2)
  let x' := x+s*z/R
  let y' := K.roof x-z/R
  change x' ∈ Icc l r → ((1+s^2)+|s| * η)*z/R < K.width x' →
    planeCart x' y' ∈ interior K.carrier
  intro hx' hWidth
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hdx : x'-x=s*z/R := by dsimp [x']; ring
  have hSec : |K.roof x'-K.roof x-s*(x'-x)| ≤ η* |x'-x| := by
    by_cases h : x = x'
    · simp [h]
    · rcases lt_or_gt_of_ne h with h|h
      · have H := hS x hx x' hx' h
        have hY : 0 < x'-x := sub_pos.mpr h
        have hEq : collarSecant K.roof x x'-s = (K.roof x'-K.roof x-s*(x'-x))/(x'-x) := by
          unfold collarSecant
          field_simp [hY.ne'] <;> ring
        rw [hEq,abs_div,abs_of_pos hY] at H
        rw [abs_of_pos hY]
        exact (div_le_iff₀ hY).mp H
      · have H := hS x' hx' x hx h
        have hY : 0 < x-x' := sub_pos.mpr h
        have hEq : collarSecant K.roof x' x-s = (K.roof x-K.roof x'-s*(x-x'))/(x-x') := by
          unfold collarSecant
          field_simp [hY.ne'] <;> ring
        rw [hEq,abs_div,abs_of_pos hY] at H
        have hNum : K.roof x'-K.roof x-s*(x'-x) = -(K.roof x-K.roof x'-s*(x-x')) := by ring
        rw [hNum,abs_neg,abs_sub_comm x' x,abs_of_pos hY]
        exact (div_le_iff₀ hY).mp H
  have hE : |K.roof x'-K.roof x-s*(x'-x)| ≤ |s| * η*z/R := by
    have hEq : |x'-x| = |s| * z/R := by
      rw [hdx,abs_div,abs_mul,abs_of_pos hz,abs_of_pos hR]
    rw [hEq] at hSec
    exact hSec.trans_eq (by ring)
  have hG : K.roof x'-y' = (1+s^2)*z/R+(K.roof x'-K.roof x-s*(x'-x)) := by
    rw [hdx]
    dsimp only [y']
    ring
  have hs : |s| ≤ (1+s^2)/2 := by nlinarith only [sq_nonneg (|s|-1),sq_abs s]
  have hLow : 0 < (1+s^2)-|s| * η := by
    have H := mul_le_mul_of_nonneg_left hη' (abs_nonneg s)
    nlinarith only [hs,H,sq_nonneg s]
  have hgt : 0 < K.roof x'-y' := by
    rw [hG]
    have H := div_pos (mul_pos hLow hz) hR
    have hn : -(|s| * η*z/R) ≤ K.roof x'-K.roof x-s*(x'-x) := by
      linarith only [hE,neg_le_abs (K.roof x'-K.roof x-s*(x'-x))]
    apply H.trans_le
    calc
      _ = (1+s^2)*z/R+(-(|s| * η*z/R)) := by ring
      _ ≤ _ := add_le_add_left hn _
  have hlt : K.roof x'-y' < K.width x' := by
    rw [hG]
    have he : K.roof x'-K.roof x-s*(x'-x) ≤ |s| * η*z/R :=
      (le_abs_self _).trans hE
    calc
      _ ≤ (1+s^2)*z/R+(|s| * η*z/R) := add_le_add_left he _
      _ = ((1+s^2)+|s| * η)*z/R := by ring
      _ < _ := hWidth
  have hxIn : x' ∈ Ioo (0 : ℝ) 1 := ⟨hl.trans_le hx'.1,hx'.2.trans_lt hr⟩
  exact K.planeCart_mem_interior_of_between (y := y') hxIn (by
    unfold DiameterAlignedBody.width at hlt
    exact ⟨by linarith only [hlt],by linarith only [hgt]⟩)


theorem actual_frame_inward_vertical_coordinates_eq (s x y z : ℝ) :
    let R := Real.sqrt (1+s^2)
    actualCollarFrame s (planeCart (x+s*z/R) (y-z/R)) =
      planeCart (collarLongitudinal s x y) (collarVertical s x y-z) := by
  let R := Real.sqrt (1+s^2)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hS : R^2=1+s^2 := Real.sq_sqrt (by positivity)
  change actualCollarFrame s (planeCart (x+s*z/R) (y-z/R)) =
    planeCart (collarLongitudinal s x y) (collarVertical s x y-z)
  rw [actualFrame_planeCart]
  congr 1
  · change (x+s*z/R+s*(y-z/R))/R = (x+s*y)/R
    ring
  · change (y-z/R-s*(x+s*z/R))/R = (y-s*x)/R-z
    calc
      _ = (y-s*x)/R - ((1+s^2)*z)/R^2 := by field_simp [hR.ne'] <;> ring
      _ = _ := by rw [hS]; field_simp [show 1+s^2 ≠ 0 by positivity]

theorem actual_roof_collar_inside_of_uniform_guard (K : DiameterAlignedBody)
    {l r s η x z d b : ℝ} (hl : 0 < l) (hr : r < 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hz : 0 < z) (hzd : z ≤ d)
    (hx : x ∈ Icc (l+d) (r-d))
    (hW : ∀ y ∈ Icc l r, b ≤ K.width y)
    (hE : (3/2)*Real.sqrt (1+s^2)*z < b)
    (hS : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x<y → |collarSecant K.roof x y-s| ≤ η) :
    let R := Real.sqrt (1+s^2)
    planeCart (x+s*z/R) (K.roof x-z/R) ∈ interior K.carrier := by
  let R := Real.sqrt (1+s^2)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR2 : R^2=1+s^2 := Real.sq_sqrt (by positivity)
  have hS' : |s| ≤ R := by
    change |s| ≤ Real.sqrt (1+s^2)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hD : |s*z/R| ≤ z := by
    rw [abs_div,abs_mul,abs_of_pos hz,abs_of_pos hR]
    have H := mul_le_mul_of_nonneg_right hS' hz.le
    exact (div_le_iff₀ hR).2 (H.trans_eq (mul_comm R z))
  have hInt : x+s*z/R ∈ Icc l r := by
    have hd := abs_le.mp hD
    exact ⟨by linarith only [hx.1,hzd,hd.1],by linarith only [hx.2,hzd,hd.2]⟩
  have hInt₀ : x ∈ Icc l r := ⟨by linarith only [hx.1,hzd,hz],
    by linarith only [hx.2,hzd,hz]⟩
  change planeCart (x+s*z/R) (K.roof x-z/R) ∈ interior K.carrier
  apply actual_roof_collar_point_inside K (s := s) (x := x) (z := z) hl hr hInt₀ hz hη hη' hS hInt
  have hs : |s| ≤ (1+s^2)/2 := by nlinarith only [sq_nonneg (|s|-1),sq_abs s]
  have hB : (1+s^2)+|s| * η ≤ (3/2)*(1+s^2) := by
    have h := mul_le_mul_of_nonneg_left hη' (abs_nonneg s)
    nlinarith only [h,hs]
  change ((1+s^2)+|s| * η)*z/R < K.width (x+s*z/R)
  calc
    _ ≤ ((3/2)*(1+s^2))*z/R :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB hz.le) hR.le
    _ = (3/2)*R*z := by rw [← hR2]; field_simp [hR.ne'] <;> ring
    _ < b := hE
    _ ≤ _ := hW _ hInt


/-- No body point lies above a fitted rotated frontier point. The
known inward point on the same physical normal line and a hypothetical
point above would put the actual frontier point in the interior by
convexity. This does not assume a supporting derivative at a corner. -/
theorem actual_fitted_frontier_is_roof
    (K : DiameterAlignedBody) {s x y v b : ℝ} (hb : 0 < b)
    (hA : (actualCollarFrame s).symm (planeCart x v) ∈ frontier K.carrier)
    (hB : (actualCollarFrame s).symm (planeCart x (v-b)) ∈ interior K.carrier)
    (hP : (actualCollarFrame s).symm (planeCart x y) ∈ K.carrier) :
    y ≤ v := by
  by_contra h
  have hy : v<y := lt_of_not_ge h
  let e := (actualCollarFrame s).symm
  let a := (y-v)/(y-v+b)
  let c := b/(y-v+b)
  have hd : 0 < y-v+b := add_pos (sub_pos.mpr hy) hb
  have ha : 0 < a := div_pos (sub_pos.mpr hy) hd
  have hc : 0 < c := div_pos hb hd
  have hSum : a+c=1 := by
    dsimp only [a,c]
    field_simp [hd.ne'] <;> ring
  have hComb : a*(v-b)+c*y=v := by
    dsimp only [a,c]
    field_simp [hd.ne'] <;> ring
  have hX : a*x+c*x=x := by rw [← add_mul,hSum,one_mul]
  have hLine : a • e (planeCart x (v-b)) + c • e (planeCart x y) = e (planeCart x v) := by
    calc
      _ = e (a • planeCart x (v-b) + c • planeCart x y) := by simp only [map_add,map_smul]
      _ = _ := by rw [← planeCart_affine,hX,hComb]
  have hSeg : e (planeCart x v) ∈ openSegment ℝ (e (planeCart x (v-b))) (e (planeCart x y)) :=
    ⟨a,c,ha,hc,hSum,hLine⟩
  exact Set.disjoint_left.mp disjoint_interior_frontier
    (K.convex.openSegment_interior_self_subset_interior hB hP hSeg) hA

#print axioms actual_roof_fragment_rotated_graph
#print axioms actual_roof_collar_point_inside
#print axioms actual_roof_collar_inside_of_uniform_guard
#print axioms actual_fitted_frontier_is_roof
end SharpSteklov
