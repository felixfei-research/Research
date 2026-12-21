import SteklovDiameterBoundary
import SteklovGraphFinite

/-!
Finite *physical* Euclidean Hausdorff-1 measure of the whole frontier.
Global Lipschitzness of the convex roof/floor at the diameter endpoints
is not assumed. Instead, on each monotone piece parametrize by
horizontal displacement plus signed vertical displacement; this
parametrizes the genuine Euclidean graph by a 1-Lipschitz map from a
bounded subset of the real line.
-/
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace SharpSteklov

private theorem euclideanGraph_dist_le_axial_sum (f : ℝ → ℝ) (x y : ℝ) :
    dist (euclideanGraph f x) (euclideanGraph f y) ≤ |x-y|+|f x-f y| := by
  rw [dist_eq_norm,euclideanGraph_sub]
  simpa only [EuclideanSpace.norm_single,Real.norm_eq_abs] using
    norm_add_le (EuclideanSpace.single (0 : Fin 2) (x-y))
      (EuclideanSpace.single (1 : Fin 2) (f x-f y))

private theorem graph_measure_finite_of_signed_mono {f : ℝ → ℝ} {I : Set ℝ} {σ : ℝ}
    (hσ : |σ| = 1) (hX : ∀ x ∈ I, x ∈ Icc (0 : ℝ) 1)
    (hY : ∀ x ∈ I, |f x| ≤ 1) (hM : MonotoneOn (fun x => σ*f x) I) :
    Measure.hausdorffMeasure 1 (euclideanGraph f '' I) < ∞ := by
  let u (x : ℝ) := σ*f x
  let g (x : ℝ) := x+u x
  let S := g '' I
  let j := Function.invFunOn g I
  let G (a : ℝ) := euclideanGraph f (j a)
  have hg : StrictMonoOn g I := by
    intro x hx y hy h
    exact add_lt_add_of_lt_of_le h (hM hx hy h.le)
  have hj (s : ℝ) (hs : s ∈ S) : j s ∈ I ∧ g (j s)=s :=
    Function.invFunOn_pos hs
  have hAbs (x y : ℝ) : |u x-u y|=|f x-f y| := by
    unfold u
    rw [← mul_sub,abs_mul,hσ,one_mul]
  have hgdist (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) :
      |x-y|+|f x-f y| = |g x-g y| := by
    rw [← hAbs]
    by_cases h : x ≤ y
    · have hu := hM hx hy h
      rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr hu),
        abs_of_nonpos (sub_nonpos.mpr (hg.monotoneOn hx hy h))]
      dsimp only [g]
      ring
    · have hyx : y ≤ x := le_of_not_ge h
      have hu := hM hy hx hyx
      rw [abs_of_nonneg (sub_nonneg.mpr hyx),abs_of_nonneg (sub_nonneg.mpr hu),
        abs_of_nonneg (sub_nonneg.mpr (hg.monotoneOn hy hx hyx))]
      dsimp only [g]
      ring
  have hLip : LipschitzOnWith 1 G S := by
    apply LipschitzOnWith.mk_one
    intro s hs t ht
    have h := (euclideanGraph_dist_le_axial_sum f (j s) (j t)).trans_eq
      (hgdist (j s) (j t) (hj s hs).1 (hj t ht).1)
    simpa only [G,(hj s hs).2,(hj t ht).2,Real.dist_eq] using h
  have hImage : G '' S = euclideanGraph f '' I := by
    ext z
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨j s,(hj s hs).1,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      let s := g x
      have hs : s ∈ S := mem_image_of_mem g hx
      have hjx : j s=x := hg.injOn (hj s hs).1 hx (hj s hs).2
      exact ⟨s,hs,congrArg (euclideanGraph f) hjx⟩
  have hB : S ⊆ Icc (-2 : ℝ) 2 := by
    rintro s ⟨x,hx,rfl⟩
    have hu : |u x| ≤ 1 := by simpa only [u,abs_mul,hσ,one_mul] using hY x hx
    have h := abs_le.mp hu
    dsimp only [g]
    exact ⟨by linarith [(hX x hx).1,h.1],by linarith [(hX x hx).2,h.2]⟩
  have hh := hLip.hausdorffMeasure_image_le (d := (1 : ℝ)) zero_le_one
  rw [hImage,ENNReal.coe_one,ENNReal.rpow_one,one_mul,hausdorffMeasure_real] at hh
  exact (hh.trans (measure_mono hB)).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

private theorem concave_mono_before_max {f : ℝ → ℝ} {p : ℝ}
    (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) (hp : p ∈ Icc (0 : ℝ) 1)
    (hMax : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ f p) : MonotoneOn f (Icc 0 p) := by
  intro x hx y hy hxy
  by_cases h : x = p
  · have h' : y = x := le_antisymm (hy.2.trans_eq h.symm) hxy
    rw [h']
  · have hd : 0 < p-x := sub_pos.mpr (lt_of_le_of_ne hx.2 h)
    let w := (y-x)/(p-x)
    have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hxy) hd.le
    have hw₁ : w ≤ 1 := by
      apply (div_le_iff₀ hd).2
      linarith [hy.2]
    have hx₁ : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1,hx.2.trans hp.2⟩
    have hc : (1-w) • f x+w • f p ≤ f ((1-w) • x+w • p) :=
      hf.2 hx₁ hp (sub_nonneg.mpr hw₁) hw (by ring)
    have hcomb : (1-w)*x+w*p=y := by
      calc
        _ = x+(p-x)*w := by ring
        _ = _ := by dsimp only [w]; rw [mul_div_cancel₀ _ hd.ne']; ring
    simp only [smul_eq_mul,hcomb] at hc
    have hW := mul_le_mul_of_nonneg_left (hMax x hx₁) hw
    calc
      _ = (1-w)*f x+w*f x := by ring
      _ ≤ _ := add_le_add_left hW _
      _ ≤ _ := hc

private theorem concave_anti_after_max {f : ℝ → ℝ} {p : ℝ}
    (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) (hp : p ∈ Icc (0 : ℝ) 1)
    (hMax : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ f p) : AntitoneOn f (Icc p 1) := by
  intro x hx y hy hxy
  by_cases h : y = p
  · have h' : x = y := le_antisymm hxy (h.trans_le hx.1)
    rw [h']
  · have hd : 0 < y-p := sub_pos.mpr (lt_of_le_of_ne hy.1 (fun e => h e.symm))
    let w := (x-p)/(y-p)
    have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hx.1) hd.le
    have hw₁ : w ≤ 1 := by
      apply (div_le_iff₀ hd).2
      linarith
    have hy₀ : y ∈ Icc (0 : ℝ) 1 := ⟨hp.1.trans hy.1,hy.2⟩
    have hc : (1-w) • f p+w • f y ≤ f ((1-w) • p+w • y) :=
      hf.2 hp hy₀ (sub_nonneg.mpr hw₁) hw (by ring)
    have hcomb : (1-w)*p+w*y=x := by
      calc
        _ = p+(y-p)*w := by ring
        _ = _ := by dsimp only [w]; rw [mul_div_cancel₀ _ hd.ne']; ring
    simp only [smul_eq_mul,hcomb] at hc
    have hW := mul_le_mul_of_nonneg_left (hMax y hy₀) (sub_nonneg.mpr hw₁)
    calc
      _ = (1-w)*f y+w*f y := by ring
      _ ≤ _ := add_le_add_right hW _
      _ ≤ _ := hc

private theorem graph_measure_finite_of_signed_concave_with_peak {f : ℝ → ℝ} {σ p : ℝ}
    (hσ : |σ|=1) (hy : ∀ x ∈ Icc (0 : ℝ) 1, |f x|≤1)
    (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x => σ*f x))
    (hp : p ∈ Icc (0 : ℝ) 1)
    (hMax : ∀ x ∈ Icc (0 : ℝ) 1, σ*f x ≤ σ*f p) :
    Measure.hausdorffMeasure 1 (euclideanGraph f '' Icc (0 : ℝ) 1) < ∞ := by
  have hL (x : ℝ) (hx : x ∈ Icc 0 p) : x ∈ Icc (0 : ℝ) 1 :=
    ⟨hx.1,hx.2.trans hp.2⟩
  have hR (x : ℝ) (hx : x ∈ Icc p 1) : x ∈ Icc (0 : ℝ) 1 :=
    ⟨hp.1.trans hx.1,hx.2⟩
  have hfL := concave_mono_before_max hf hp hMax
  have hfR := concave_anti_after_max hf hp hMax
  have hMono : MonotoneOn (fun x => (-σ)*f x) (Icc p 1) := by
    intro x hx y hy hxy
    simpa only [neg_mul] using neg_le_neg (hfR hx hy hxy)
  have hLF := graph_measure_finite_of_signed_mono hσ hL (fun x hx => hy x (hL x hx)) hfL
  have hRF := graph_measure_finite_of_signed_mono (by simpa only [abs_neg] using hσ) hR
    (fun x hx => hy x (hR x hx)) hMono
  rw [← Icc_union_Icc_eq_Icc hp.1 hp.2,image_union]
  exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hLF,hRF⟩)

namespace DiameterAlignedBody

theorem actual_frontier_eq_two_full_graphs (K : DiameterAlignedBody) :
    frontier K.carrier = euclideanGraph K.roof '' Icc (0 : ℝ) 1 ∪
      euclideanGraph K.floor '' Icc (0 : ℝ) 1 := by
  ext z
  constructor
  · intro hz
    have hK : z ∈ K.carrier := by
      have hh := frontier_subset_closure hz
      rwa [K.compact.isClosed.closure_eq] at hh
    let x := euclideanX z
    let y := euclideanY z
    have hx : x ∈ Icc (0 : ℝ) 1 := K.x_mem_unit hK
    have hCart : planeCart x y=z := planeCart_reconstruct z
    have hY : y ∈ K.verticalSection x := by change planeCart x y ∈ K.carrier; rwa [hCart]
    by_cases hI : x ∈ Ioo (0 : ℝ) 1
    · have hz' : planeCart x y ∈ frontier K.carrier := by rwa [hCart]
      rcases (K.actual_frontier_vertical_iff hI).1 hz' with e|e
      · left
        exact ⟨x,hx,by change planeCart x (K.roof x)=z; rw [← e]; exact hCart⟩
      · right
        exact ⟨x,hx,by change planeCart x (K.floor x)=z; rw [← e]; exact hCart⟩
    · have hEnd : x=0 ∨ x=1 := by
        by_contra hn
        push_neg at hn
        exact hI ⟨lt_of_le_of_ne hx.1 hn.1.symm,lt_of_le_of_ne hx.2 hn.2⟩
      have hR := K.section_ends_zero hEnd (K.roof_mem hx)
      have hy := K.section_ends_zero hEnd hY
      left
      exact ⟨x,hx,by change planeCart x (K.roof x)=z; rw [hR,← hy]; exact hCart⟩
  · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact K.roof_mem_actual_frontier hx
    · exact K.floor_mem_actual_frontier hx

theorem actual_frontier_hausdorff_measure_finite (K : DiameterAlignedBody) :
    Measure.hausdorffMeasure 1 (frontier K.carrier) < ∞ := by
  have hne : K.carrier.Nonempty := ⟨_,K.left_point⟩
  let Y := euclideanY
  have hY : Continuous Y := euclideanY_lipschitz.continuous
  obtain ⟨z,hz,hmax⟩ := K.compact.exists_isMaxOn hne hY.continuousOn
  obtain ⟨w,hw,hmin⟩ := K.compact.exists_isMaxOn hne hY.neg.continuousOn
  let a := euclideanX z
  let b := euclideanX w
  have ha := K.x_mem_unit hz
  have hb := K.x_mem_unit hw
  have hZ : Y z ∈ K.verticalSection a := by
    change planeCart (euclideanX z) (euclideanY z) ∈ K.carrier
    rwa [planeCart_reconstruct]
  have hW : Y w ∈ K.verticalSection b := by
    change planeCart (euclideanX w) (euclideanY w) ∈ K.carrier
    rwa [planeCart_reconstruct]
  have hR (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |K.roof x| ≤ 1 := by
    have hz' : planeCart x (K.roof x) ∈ K.carrier := K.roof_mem hx
    exact abs_le.mpr (by simpa only [planeCart_y] using K.y_mem_unit hz')
  have hF (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |K.floor x| ≤ 1 := by
    have hw' : planeCart x (K.floor x) ∈ K.carrier := K.floor_mem hx
    exact abs_le.mpr (by simpa only [planeCart_y] using K.y_mem_unit hw')
  have hRoof (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : K.roof x ≤ K.roof a := by
    have hm : Y (planeCart x (K.roof x)) ≤ Y z :=
      hmax (show planeCart x (K.roof x) ∈ K.carrier from K.roof_mem hx)
    exact (show K.roof x ≤ Y z by simpa only [Y,planeCart_y] using hm).trans (K.le_roof hZ)
  have hFloor (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : -K.floor x ≤ -K.floor b := by
    have hm : -Y (planeCart x (K.floor x)) ≤ -Y w :=
      hmin (show planeCart x (K.floor x) ∈ K.carrier from K.floor_mem hx)
    exact (show -K.floor x ≤ -Y w by simpa only [Y,planeCart_y] using hm).trans
      (neg_le_neg (K.floor_le hW))
  have hUpper := graph_measure_finite_of_signed_concave_with_peak (σ := 1) (by norm_num)
    hR (by simpa only [one_mul] using K.roof_concave) ha
    (fun x hx => by simpa only [one_mul] using hRoof x hx)
  have hLower := graph_measure_finite_of_signed_concave_with_peak (σ := -1) (by norm_num)
    hF (by simpa only [neg_mul,one_mul] using K.floor_convex.neg) hb
    (fun x hx => by simpa only [neg_mul,one_mul] using hFloor x hx)
  rw [K.actual_frontier_eq_two_full_graphs]
  exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hUpper,hLower⟩)

#print axioms actual_frontier_hausdorff_measure_finite

end DiameterAlignedBody
end SharpSteklov
