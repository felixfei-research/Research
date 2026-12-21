import SteklovActualCollarBufferGeometry
import SteklovActualClampedLocalForm

/-!
A fully fitted actual rotated collar from a single genuine concave roof
window and a positive physical width guard. The protected support stays
in its prescribed original horizontal window and above the original
midline by a fixed margin. These statements concern actual closed-body
points, including the exposed physical trace at zero inward depth.
-/
noncomputable section
open Set Metric
open scoped NNReal
namespace SharpSteklov

namespace DiameterAlignedBody

theorem actual_roof_fitted_collar_window_with_support (K : DiameterAlignedBody)
    {l r p q s η h b : ℝ} (hl : 0<l) (hr : r<1)
    (hp : l+2*h≤p) (hq : q≤r-2*h) (hpq : p<q) (hh : 0<h)
    (hη : 0≤η) (hη' : η≤1)
    (hW : ∀ x ∈ Icc l r,b≤K.width x)
    (hDepth : (3/2)*Real.sqrt (1+s^2)*(2*h)<b/4)
    (hS : ∀ x ∈ Icc l r,∀ y ∈ Icc l r,x<y → |collarSecant K.roof x y-s|≤η) :
    let a := actualGraphLongitudinal K.roof s p
    let d := actualGraphLongitudinal K.roof s q
    let R := actualCollarFrame s
    ∃ c : ℝ → ℝ, a<d ∧ LipschitzWith (2*η).toNNReal c ∧
      (actualCollarInterior a d h c ⊆ (fun z => R z) '' interior K.carrier) ∧
      (actualCollarTop a d h c ⊆ (fun z => R z) '' frontier K.carrier) ∧
      (∀ z ∈ (fun z => R z) '' K.carrier,
        euclideanX z ∈ Ioo a d → euclideanY z-c (euclideanX z)≤h) ∧
      (∀ z : Plane,euclideanX (R z) ∈ Ioo a d →
        euclideanY (R z)-c (euclideanX (R z)) ∈ Ioc (-h) h →
        euclideanX z ∈ Icc (p-2*h) (q+2*h) ∧
          (K.roof (euclideanX z)+K.floor (euclideanX z))/2+b/4≤euclideanY z) := by
  let a := actualGraphLongitudinal K.roof s p
  let d := actualGraphLongitudinal K.roof s q
  let R := actualCollarFrame s
  let N := Real.sqrt (1+s^2)
  change (3/2)*N*(2*h)<b/4 at hDepth
  have hNp : 0<N := Real.sqrt_pos.2 (by positivity)
  have hb : 0<b := by
    have e := mul_pos (mul_pos (by norm_num : (0:ℝ)<3/2) hNp) (by positivity : 0<2*h)
    linarith only [e,hDepth]
  have hp0 : 0<p := by linarith only [hl,hp,hh]
  have hq1 : q<1 := by linarith only [hr,hq,hh]
  have hSub : Icc p q ⊆ Icc l r := by
    intro x hx
    exact ⟨by linarith only [hx.1,hp,hh],by linarith only [hx.2,hq,hh]⟩
  have hfCont : ContinuousOn K.roof (Icc p q) := by
    intro x hx
    exact (K.roof_continuousAt_central ⟨hp0.trans_le hx.1,hx.2.trans_lt hq1⟩).continuousWithinAt
  obtain ⟨f,h_ad,_,hfLip,hGraph,hTop⟩ :=
    actual_roof_fragment_rotated_graph K (s := s) hp0.le hq1.le hpq hη hη' hfCont
      (fun x hx y hy hxy => hS x (hSub hx) y (hSub hy) hxy)
  change 0<d-a at h_ad
  have had : a<d := sub_pos.mp h_ad
  let c (X : ℝ) := f (collarClamp a d X)-h
  have hcVal (X : ℝ) (hX : X ∈ Icc a d) : c X = f X-h := by
    dsimp only [c]
    rw [collarClamp_eq_of_mem hX]
  have hC : LipschitzWith (2*η).toNNReal c := by
    have hClamp : LipschitzWith 1 (collarClamp a d) :=
      (LipschitzWith.id.const_max a).const_min d
    have hImage : MapsTo (collarClamp a d) univ (Icc a d) := by
      intro x _
      exact ⟨le_min had.le (le_max_left _ _),min_le_left _ _⟩
    have hComp : LipschitzWith (2*η).toNNReal (f ∘ collarClamp a d) := by
      rw [← lipschitzOnWith_univ]
      simpa only [mul_one] using hfLip.comp hClamp.lipschitzOnWith hImage
    simpa only [c,Function.comp_apply,Pi.sub_apply,add_zero] using
      hComp.sub (LipschitzWith.const (α := ℝ) h)
  have hLift (X : ℝ) (hX : X ∈ Icc a d) :
      ∃ x ∈ Icc p q,collarLongitudinal s x (K.roof x)=X ∧
        collarVertical s x (K.roof x)=f X := by
    have hE : planeCart X (f X) ∈ euclideanGraph f '' Icc a d := ⟨X,hX,rfl⟩
    rw [← hGraph] at hE
    obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := hE
    exact ⟨x,hx,congrArg euclideanX he,congrArg euclideanY he⟩
  have hLiftShift {X x : ℝ}
      (hX : collarLongitudinal s x (K.roof x)=X) (hY : collarVertical s x (K.roof x)=f X)
      (z : ℝ) :
      R.symm (planeCart X (f X-z)) = planeCart (x+s*z/N) (K.roof x-z/N) := by
    have e := actual_frame_inward_vertical_coordinates_eq s x (K.roof x) z
    change R (planeCart (x+s*z/N) (K.roof x-z/N)) =
      planeCart (collarLongitudinal s x (K.roof x)) (collarVertical s x (K.roof x)-z) at e
    rw [hX,hY] at e
    rw [← e,R.symm_apply_apply]
  have hInteriorAlongNormal (X : ℝ) (hX : X ∈ Icc a d) (z : ℝ) (hz : 0<z) (hz' : z≤2*h) :
      R.symm (planeCart X (f X-z)) ∈ interior K.carrier := by
    obtain ⟨x,hx,hXL,hYL⟩ := hLift X hX
    rw [hLiftShift hXL hYL z]
    have hM : x ∈ Icc (l+2*h) (r-2*h) := ⟨hp.trans hx.1,hx.2.trans hq⟩
    have hN : (3/2)*N*z<b := by
      have he := mul_le_mul_of_nonneg_left hz'
        (mul_nonneg (by norm_num : (0:ℝ)≤3/2) hNp.le)
      linarith only [he,hb,hDepth]
    exact actual_roof_collar_inside_of_uniform_guard K hl hr hη hη' hz hz' hM hW hN hS
  refine ⟨c,had,hC,?_,?_,?_,?_⟩
  · intro z hz
    change euclideanX z ∈ Ioo a d ∧ euclideanY z-c (euclideanX z) ∈ Ioo (-h) h at hz
    let X := euclideanX z
    let u := f X-euclideanY z
    have hX : X ∈ Icc a d := Ioo_subset_Icc_self hz.1
    have hhgh := hcVal X hX
    have hLT : 0<u := by linarith only [hz.2.2,hhgh]
    have hLE : u≤2*h := by linarith only [hz.2.1,hhgh]
    have hi := hInteriorAlongNormal X hX u hLT hLE
    have he : planeCart X (f X-u)=z := by
      rw [show f X-u=euclideanY z by dsimp only [u]; ring,planeCart_reconstruct]
    rw [he] at hi
    exact ⟨R.symm z,hi,R.apply_symm_apply z⟩
  · rintro _ ⟨X,hX,rfl⟩
    have e : c X+h=f X := by linarith only [hcVal X hX]
    change planeCart X (c X+h) ∈ (fun z => R z) '' frontier K.carrier
    rw [e]
    exact hTop ⟨X,hX,rfl⟩
  · intro z hz hXo
    let X := euclideanX z
    let Y := euclideanY z
    have hX : X ∈ Icc a d := Ioo_subset_Icc_self hXo
    have hA : R.symm (planeCart X (f X)) ∈ frontier K.carrier := by
      obtain ⟨v,hv,he⟩ := hTop (show planeCart X (f X) ∈ euclideanGraph f '' Icc a d from ⟨X,hX,rfl⟩)
      change R v=planeCart X (f X) at he
      rw [← he,R.symm_apply_apply]
      exact hv
    have hB := hInteriorAlongNormal X hX h hh (by linarith only [hh])
    have hP : R.symm (planeCart X Y) ∈ K.carrier := by
      change R.symm (planeCart (euclideanX z) (euclideanY z)) ∈ K.carrier
      rw [planeCart_reconstruct]
      obtain ⟨v,hv,hv'⟩ := hz
      change R v=z at hv'
      rw [← hv',R.symm_apply_apply]
      exact hv
    have e := actual_fitted_frontier_is_roof K hh hA hB hP
    linarith only [e,hcVal X hX]
  · intro z hXo hYv
    let X := euclideanX (R z)
    let Y := euclideanY (R z)
    let u := f X-Y
    have hX : X ∈ Icc a d := Ioo_subset_Icc_self hXo
    have hU0 : 0≤u := by linarith only [hYv.2,hcVal X hX]
    have hU1 : u≤2*h := by linarith only [hYv.1,hcVal X hX]
    obtain ⟨x,hx,hXL,hYL⟩ := hLift X hX
    have step := hLiftShift hXL hYL u
    have hfY : f X-u=Y := by dsimp only [u]; ring
    rw [hfY] at step
    change R.symm (planeCart (euclideanX (R z)) (euclideanY (R z))) = _ at step
    rw [planeCart_reconstruct,R.symm_apply_apply] at step
    let x' := x+s*u/N
    let y' := K.roof x-u/N
    have hSx : |x'-x|≤u := actual_inward_roof_shift_horizontal s x u hU0
    have ha : x' ∈ Icc (p-2*h) (q+2*h) := by
      have hB := abs_le.mp hSx
      exact ⟨by linarith only [hB.1,hU1,hx.1],by linarith only [hB.2,hU1,hx.2]⟩
    have hb' : x' ∈ Icc l r := ⟨by linarith only [ha.1,hp],by linarith only [ha.2,hq]⟩
    have hL : K.roof x'-y'≤(3/2)*N*u :=
      actual_inward_roof_shift_depth K (hSub hx) hU0 hη hη' hS hb'
    have hU := mul_le_mul_of_nonneg_left hU1
      (mul_nonneg (by norm_num : (0:ℝ)≤3/2) hNp.le)
    have hWidth := hW x' hb'
    change b≤K.roof x'-K.floor x' at hWidth
    have hVertical : (K.roof x'+K.floor x')/2+b/4≤y' := by
      linarith only [hL,hU,hDepth,hWidth]
    have hx'z : euclideanX z=x' := congrArg euclideanX step
    have hy'z : euclideanY z=y' := congrArg euclideanY step
    rw [hx'z,hy'z]
    exact ⟨ha,hVertical⟩

#print axioms actual_roof_fitted_collar_window_with_support
end DiameterAlignedBody
end SharpSteklov
