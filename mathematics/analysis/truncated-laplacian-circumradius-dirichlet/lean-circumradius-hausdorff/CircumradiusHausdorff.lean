import CircumradiusPerimeter
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace Circumradius
open Set Filter Metric MeasureTheory
open scoped BigOperators InnerProductSpace Topology
noncomputable section

theorem compact_hausdorff_point_exists {E : Type*} [MetricSpace E]
    (K L : Set E) (hK : IsCompact K) (hL : IsCompact L) (hNK : K.Nonempty) (hNL : L.Nonempty)
    (x : E) (hx : x∈K) : ∃ y∈L,dist x y≤hausdorffDist K L := by
  obtain ⟨y,hy,he⟩ := hL.exists_infDist_eq_dist hNL x
  have hFin := hausdorffEdist_ne_top_of_nonempty_of_bounded hNK hNL hK.isBounded hL.isBounded
  exact ⟨y,hy,he.symm.trans_le (infDist_le_hausdorffDist_of_mem hx hFin)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def minimumEnclosingRadius (K : Set E) : ℝ := sInf (range (enclosingRadiusAt K))

theorem minimumEnclosingRadius_eq_of_minimizer (K : Set E) (hK : IsCompact K) (hN : K.Nonempty)
    (b : E) (hb : ∀ c,enclosingRadiusAt K b≤enclosingRadiusAt K c) :
    minimumEnclosingRadius K=enclosingRadiusAt K b := by
  let S := range (enclosingRadiusAt K)
  have hB : BddBelow S := ⟨enclosingRadiusAt K b,by rintro _ ⟨c,rfl⟩; exact hb c⟩
  exact le_antisymm (csInf_le hB (mem_range_self _))
    (le_csInf ⟨_,mem_range_self b⟩ (by rintro _ ⟨c,rfl⟩; exact hb c))

theorem radius_at_le_add_hausdorff (K L : Set E) (hK : IsCompact K) (hL : IsCompact L)
    (hNK : K.Nonempty) (hNL : L.Nonempty) (b : E) :
    enclosingRadiusAt K b ≤ enclosingRadiusAt L b+hausdorffDist K L := by
  obtain ⟨x,hx,hr⟩ := enclosingRadiusAt_achieved K hK hNK b
  obtain ⟨y,hy,hxy⟩ := compact_hausdorff_point_exists K L hK hL hNK hNL x hx
  rw [hr]
  have H := norm_add_le (x-y) (y-b)
  rw [sub_add_sub_cancel,← dist_eq_norm x y] at H
  linarith only [H,hxy,enclosingRadiusAt_upper L hL hNL b y hy]

theorem minimumEnclosingRadius_hausdorff_lipschitz (K L : Set E) (hK : IsCompact K) (hL : IsCompact L)
    (hNK : K.Nonempty) (hNL : L.Nonempty) :
    |minimumEnclosingRadius K-minimumEnclosingRadius L|≤hausdorffDist K L := by
  obtain ⟨b,hb⟩ := exists_circumcenter K hK hNK
  obtain ⟨c,hc⟩ := exists_circumcenter L hL hNL
  rw [minimumEnclosingRadius_eq_of_minimizer K hK hNK b hb,
    minimumEnclosingRadius_eq_of_minimizer L hL hNL c hc,abs_sub_le_iff]
  have h1 := radius_at_le_add_hausdorff K L hK hL hNK hNL c
  have h2 := radius_at_le_add_hausdorff L K hL hK hNL hNK b
  rw [(show hausdorffDist L K=hausdorffDist K L from hausdorffDist_comm)] at h2
  constructor
  · linarith only [hb c,h1]
  · linarith only [hc b,h2]

theorem planarProjection_abs_le_norm (θ : ℝ) (z : ℂ) :
    |planarProjection θ z|≤‖z‖ := by
  rw [planarProjection_cos_arg,abs_mul,abs_of_nonneg (norm_nonneg _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)

theorem planar_projection_support_one_side (K L : Set ℂ) (hK : IsCompact K) (hL : IsCompact L)
    (hNK : K.Nonempty) (hNL : L.Nonempty) (θ : ℝ) :
    sSup (planarProjection θ '' K)≤sSup (planarProjection θ '' L)+hausdorffDist K L := by
  let f := planarProjection θ
  obtain ⟨x,hx,he⟩ := hK.exists_sSup_image_eq hNK f.continuous.continuousOn
  obtain ⟨y,hy,hxy⟩ := compact_hausdorff_point_exists K L hK hL hNK hNL x hx
  have hB := (hL.image f.continuous).bddAbove
  have hyV := le_csSup hB (mem_image_of_mem f hy)
  have hp := (le_abs_self (f (x-y))).trans (planarProjection_abs_le_norm θ (x-y))
  rw [map_sub,← dist_eq_norm] at hp
  change sSup (f '' K)≤sSup (f '' L)+hausdorffDist K L
  rw [he]
  linarith only [hyV,hxy,hp]

theorem planar_projection_infsupport_one_side (K L : Set ℂ) (hK : IsCompact K) (hL : IsCompact L)
    (hNK : K.Nonempty) (hNL : L.Nonempty) (θ : ℝ) :
    sInf (planarProjection θ '' L)≤sInf (planarProjection θ '' K)+hausdorffDist K L := by
  let f := planarProjection θ
  obtain ⟨x,hx,he⟩ := hK.exists_sInf_image_eq hNK f.continuous.continuousOn
  obtain ⟨y,hy,hxy⟩ := compact_hausdorff_point_exists K L hK hL hNK hNL x hx
  have hB := (hL.image f.continuous).bddBelow
  have hyV := csInf_le hB (mem_image_of_mem f hy)
  have hp := (le_abs_self (f (y-x))).trans (planarProjection_abs_le_norm θ (y-x))
  rw [map_sub,← dist_eq_norm,dist_comm y x] at hp
  change sInf (f '' L)≤sInf (f '' K)+hausdorffDist K L
  rw [he]
  linarith only [hyV,hxy,hp]

theorem cauchyConvexPerimeter_hausdorff_lipschitz (K L : Set ℂ) (hK : IsCompact K) (hL : IsCompact L)
    (hNK : K.Nonempty) (hNL : L.Nonempty) :
    |cauchyConvexPerimeter K-cauchyConvexPerimeter L|≤2*Real.pi*hausdorffDist K L := by
  have hBoth (θ : ℝ) : |planarWidth K θ-planarWidth L θ|≤2*hausdorffDist K L := by
    apply abs_sub_le_iff.mpr
    have ha := planar_projection_support_one_side K L hK hL hNK hNL θ
    have hb := planar_projection_infsupport_one_side K L hK hL hNK hNL θ
    have hc := planar_projection_support_one_side L K hL hK hNL hNK θ
    have hd := planar_projection_infsupport_one_side L K hL hK hNL hNK θ
    rw [(show hausdorffDist L K=hausdorffDist K L from hausdorffDist_comm)] at hc hd
    unfold planarWidth
    constructor <;> linarith only [ha,hb,hc,hd]
  have h1 := (planarWidth_continuous K hK).intervalIntegrable (μ:=volume) 0 Real.pi
  have h2 := (planarWidth_continuous L hL).intervalIntegrable (μ:=volume) 0 Real.pi
  unfold cauchyConvexPerimeter
  rw [← intervalIntegral.integral_sub h1 h2]
  refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_
  have hg : (∫ θ in (0:ℝ)..Real.pi, (2*hausdorffDist K L))=2*Real.pi*hausdorffDist K L := by
    rw [intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul]
    ring
  rw [← hg]
  exact intervalIntegral.integral_mono_on Real.pi_pos.le ((h1.sub h2).abs)
    (continuous_const.intervalIntegrable _ _) (fun θ _=>hBoth θ)

end
end Circumradius

namespace Circumradius
open Set Filter Metric MeasureTheory
open scoped BigOperators InnerProductSpace Topology
noncomputable section

theorem convex_of_compact_hausdorff_limit
    (K : Set ℂ) (hK : IsCompact K) (hNK : K.Nonempty) (L : ℕ→Set ℂ)
    (hL : ∀ n,IsCompact (L n)) (hNL : ∀ n,(L n).Nonempty) (hC : ∀ n,Convex ℝ (L n))
    (hT : Tendsto (fun n=>hausdorffDist (L n) K) atTop (𝓝 0)) : Convex ℝ K := by
  classical
  intro x hx y hy a b ha hb h1
  choose xn hxn hxD using fun n=>compact_hausdorff_point_exists K (L n) hK (hL n) hNK (hNL n) x hx
  choose yn hyn hyD using fun n=>compact_hausdorff_point_exists K (L n) hK (hL n) hNK (hNL n) y hy
  have hRev : Tendsto (fun n=>hausdorffDist K (L n)) atTop (𝓝 0) := by
    simpa only [show (fun n=>hausdorffDist K (L n))=(fun n=>hausdorffDist (L n) K) from
      funext (fun n=>hausdorffDist_comm)] using hT
  have hxT : Tendsto xn atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _=>dist_nonneg) (fun n=>dist_comm x (xn n) ▸ hxD n) hRev
  have hyT : Tendsto yn atTop (𝓝 y) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _=>dist_nonneg) (fun n=>dist_comm y (yn n) ▸ hyD n) hRev
  let z := a • x+b • y
  let zn := fun n=>a • xn n+b • yn n
  have hzT : Tendsto zn atTop (𝓝 z) := (hxT.const_smul a).add (hyT.const_smul b)
  have hzV (n : ℕ) : zn n∈L n := hC n (hxn n) (hyn n) ha hb h1
  choose wn hwn hwD using fun n=>compact_hausdorff_point_exists (L n) K (hL n) hK (hNL n) hNK (zn n) (hzV n)
  have hwT : Tendsto wn atTop (𝓝 z) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _=>dist_nonneg) (fun n=>?_ ) (by simpa using hT.add (tendsto_iff_dist_tendsto_zero.mp hzT))
    exact (dist_triangle (wn n) (zn n) z).trans (add_le_add_right (dist_comm (zn n) (wn n) ▸ hwD n) _)
  exact hK.isClosed.mem_of_tendsto hwT (Eventually.of_forall hwn)

set_option maxHeartbeats 1800000 in
theorem planar_compact_convex_without_interior_is_segment
    (K : Set ℂ) (hK : IsCompact K) (hN : K.Nonempty) (hC : Convex ℝ K)
    (hEmpty : ¬(interior K).Nonempty) :
    ∃ x y : ℂ, x∈K ∧ y∈K ∧ K=segment ℝ x y := by
  classical
  have hCol : Collinear ℝ K := by
    rw [collinear_iff_finrank_le_one,← direction_affineSpan]
    by_contra! h
    have hl := Submodule.finrank_le (affineSpan ℝ K).direction
    have he : Module.finrank ℝ (affineSpan ℝ K).direction=Module.finrank ℝ ℂ := by
      rw [Complex.finrank_real_complex] at hl ⊢
      omega
    have hdir := Submodule.eq_top_of_finrank_eq he
    have hNX : ((affineSpan ℝ K : AffineSubspace ℝ ℂ) : Set ℂ).Nonempty :=
      hN.mono (subset_affineSpan ℝ K)
    have ht := (AffineSubspace.direction_eq_top_iff_of_nonempty hNX).mp hdir
    exact hEmpty (hC.interior_nonempty_iff_affineSpan_eq_top.mpr ht)
  have hP : (K×ˢK).Nonempty := hN.prod hN
  have hDist : Continuous (fun p : ℂ × ℂ=>dist p.1 p.2) := continuous_fst.dist continuous_snd
  obtain ⟨p,hp,hMax⟩ := (hK.prod hK).exists_isMaxOn hP hDist.continuousOn
  let x := p.1
  let y := p.2
  have hx : x∈K := hp.1
  have hy : y∈K := hp.2
  have hd (u v : ℂ) (hu : u∈K) (hv : v∈K) : dist u v≤dist x y := hMax (mk_mem_prod hu hv)
  refine ⟨x,y,hx,hy,subset_antisymm ?_ (hC.segment_subset hx hy)⟩
  intro z hz
  by_cases hxy : x=y
  · have h := hd z x hz hx
    rw [← hxy,dist_self] at h
    have he := dist_eq_zero.mp (le_antisymm h dist_nonneg)
    simpa only [← hxy,segment_same,he,mem_singleton_iff]
  · have hp := hCol.mem_affineSpan_of_mem_of_ne hx hy hz hxy
    have heZ : (z-x)+ᵥ x=z := by
      change (z-x)+x=z
      abel
    rw [← heZ,vadd_left_mem_affineSpan_pair] at hp
    obtain ⟨t,ht⟩ := hp
    change t • (y-x)=z-x at ht
    have hZ : z=x+t • (y-x) := by rw [ht]; abel
    have hδ : 0<‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he=>hxy he.symm))
    have h1 := hd z x hz hx
    have h2 := hd z y hz hy
    rw [dist_eq_norm,ht.symm,norm_smul,Real.norm_eq_abs,
      dist_eq_norm,norm_sub_rev x y] at h1
    have hA : z-y=(t-1) • (y-x) := by rw [hZ]; module
    rw [dist_eq_norm,hA,norm_smul,Real.norm_eq_abs,
      dist_eq_norm,norm_sub_rev x y] at h2
    have hu := abs_le.mp ((mul_le_mul_iff_left₀ hδ).mp
      (show |t| * ‖y-x‖≤1*‖y-x‖ from by simpa only [one_mul] using h1))
    have hl := abs_le.mp ((mul_le_mul_iff_left₀ hδ).mp
      (show |t-1| * ‖y-x‖≤1*‖y-x‖ from by simpa only [one_mul] using h2))
    rw [segment_eq_image]
    refine ⟨t,⟨by linarith only [hl.1],hu.2⟩,?_⟩
    rw [hZ]
    module

theorem minimumEnclosingRadius_segment (x y : ℂ) :
    minimumEnclosingRadius (segment ℝ x y)=dist x y/2 := by
  let K := segment ℝ x y
  let b := (1/2:ℝ) • (x+y)
  have hK : IsCompact K := by
    unfold K
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hx : x∈K := left_mem_segment ℝ x y
  have hy : y∈K := right_mem_segment ℝ x y
  have hN : K.Nonempty := ⟨x,hx⟩
  have hLower (c : ℂ) : dist x y/2 ≤ enclosingRadiusAt K c := by
    have h1 := enclosingRadiusAt_upper K hK hN c x hx
    have h2 := enclosingRadiusAt_upper K hK hN c y hy
    have H := dist_triangle x c y
    rw [dist_eq_norm x c,dist_comm c y,dist_eq_norm y c] at H
    linarith only [h1,h2,H]
  have hUpper : enclosingRadiusAt K b≤dist x y/2 := by
    unfold enclosingRadiusAt
    apply csSup_le (hN.image _)
    rintro _ ⟨z,hz,rfl⟩
    have hZ : z∈segment ℝ x y := hz
    rw [segment_eq_image] at hZ
    obtain ⟨t,ht,rfl⟩ := hZ
    have he : (1-t) • x+t • y-b=(t-1/2) • (y-x) := by
      apply Complex.ext <;> simp only [b,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring
    show ‖(1-t) • x+t • y-b‖≤dist x y/2
    rw [he,norm_smul,Real.norm_eq_abs,dist_eq_norm,norm_sub_rev x y]
    have hAbs : |t-1/2|≤1/2 := abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    have H := mul_le_mul_of_nonneg_right hAbs (norm_nonneg (y-x))
    linarith only [H]
  rw [minimumEnclosingRadius_eq_of_minimizer K hK hN b (fun c=>hUpper.trans (hLower c))]
  exact le_antisymm hUpper (hLower b)

end
end Circumradius

namespace Circumradius
open Set Filter Metric MeasureTheory
open scoped BigOperators InnerProductSpace Topology
noncomputable section

theorem hausdorff_limit_of_fixed_perimeter_minimizers_is_segment
    (P : ℝ) (hP : 0<P) (Ω : ℕ→Set ℂ)
    (hO : ∀ n,IsOpen (Ω n)) (hC : ∀ n,Convex ℝ (Ω n)) (hB : ∀ n,Bornology.IsBounded (Ω n))
    (hN : ∀ n,(Ω n).Nonempty) (hPΩ : ∀ n,cauchyConvexPerimeter (closure (Ω n))=P)
    (hμ : Tendsto (fun n=>sSup (admissibleLargestHessianParameters (Ω n))) atTop
      (𝓝 (4*Real.pi^2/P^2)))
    (K : Set ℂ) (hK : IsCompact K) (hNK : K.Nonempty)
    (hT : Tendsto (fun n=>hausdorffDist (closure (Ω n)) K) atTop (𝓝 0)) :
    ∃ x y : ℂ, K=segment ℝ x y ∧ dist x y=P/2 := by
  classical
  let L := fun n=>closure (Ω n)
  have hL (n : ℕ) : IsCompact (L n) := (hB n).isCompact_closure
  have hNL (n : ℕ) : (L n).Nonempty := (hN n).mono subset_closure
  have hCL : Convex ℝ K := convex_of_compact_hausdorff_limit K hK hNK L hL hNL (fun n=>(hC n).closure) hT
  let perimeter := fun n=>cauchyConvexPerimeter (L n)
  have hPT : Tendsto perimeter atTop (𝓝 (cauchyConvexPerimeter K)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h0 : Tendsto (fun n=>2*Real.pi*hausdorffDist (L n) K) atTop (𝓝 0) := by
      simpa only [mul_zero] using hT.const_mul (2*Real.pi)
    refine squeeze_zero (f:=fun n:ℕ=>dist (perimeter n) (cauchyConvexPerimeter K)) (fun _=>dist_nonneg) ?_ h0
    intro n
    change dist (perimeter n) (cauchyConvexPerimeter K)≤_
    rw [Real.dist_eq]
    exact cauchyConvexPerimeter_hausdorff_lipschitz (L n) K (hL n) hK (hNL n) hNK
  have hPK : cauchyConvexPerimeter K=P := by
    apply tendsto_nhds_unique hPT
    simpa only [perimeter,hPΩ,L] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>P) atTop (𝓝 P))
  let R := minimumEnclosingRadius K
  let r := fun n=>minimumEnclosingRadius (L n)
  have hRT : Tendsto r atTop (𝓝 R) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (f:=fun n:ℕ=>dist (r n) R) (fun _=>dist_nonneg) ?_ hT
    intro n
    change dist (r n) R≤_
    rw [Real.dist_eq]
    exact minimumEnclosingRadius_hausdorff_lipschitz (L n) K (hL n) hK (hNL n) hNK
  have hI (n : ℕ) : (4*(r n)^2)*sSup (admissibleLargestHessianParameters (Ω n))=Real.pi^2 := by
    obtain ⟨b,hb,he⟩ := largest_hessian_principal_eigenvalue_eq_circumradius (Ω n) (hO n) (hC n) (hB n) (hN n)
    have hRb := positive_circumradius (Ω n) (hO n) (hL n) (hN n) b
    change (4*(minimumEnclosingRadius (L n))^2)*_ = _
    rw [minimumEnclosingRadius_eq_of_minimizer (L n) (hL n) (hNL n) b hb,he]
    field_simp [ne_of_gt hRb] <;> ring
  have hProduct := ((hRT.pow 2).const_mul 4).mul hμ
  have hEq : (4*R^2)*(4*Real.pi^2/P^2)=Real.pi^2 := by
    apply tendsto_nhds_unique hProduct
    simpa only [hI] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>Real.pi^2) atTop (𝓝 (Real.pi^2)))
  have hCross : (16*R^2)*Real.pi^2 = (P^2)*Real.pi^2 := by
    field_simp [ne_of_gt hP] at hEq
    nlinarith only [hEq]
  have hSq : 16*R^2=P^2 := mul_right_cancel₀ (pow_ne_zero _ (ne_of_gt Real.pi_pos)) hCross
  obtain ⟨b,hMin⟩ := exists_circumcenter K hK hNK
  have heR : R=enclosingRadiusAt K b := minimumEnclosingRadius_eq_of_minimizer K hK hNK b hMin
  obtain ⟨z,hz⟩ := hNK
  have hR0 : 0≤R := by
    rw [heR]
    exact (norm_nonneg _).trans (enclosingRadiusAt_upper K hK ⟨z,hz⟩ b z hz)
  have hR : R=P/4 := (sq_eq_sq₀ hR0 (by positivity)).mp (by nlinarith only [hSq])
  have hEmpty : ¬(interior K).Nonempty := by
    intro hV
    have hCl : closure (interior K)=K :=
      (hCL.closure_interior_eq_closure_of_nonempty_interior hV).trans hK.isClosed.closure_eq
    have hRstrict := perimeter_strictly_exceeds_four_circumradius (interior K) isOpen_interior
      hCL.interior (hK.isBounded.subset interior_subset) hV b
        (by rw [hCl]; exact hMin)
    rw [hCl,← heR,hR,hPK] at hRstrict
    linarith only [hRstrict]
  obtain ⟨x,y,_,_,hSeg⟩ := planar_compact_convex_without_interior_is_segment K hK ⟨z,hz⟩ hCL hEmpty
  have he : R=dist x y/2 := by
    change minimumEnclosingRadius K=_
    rw [hSeg,minimumEnclosingRadius_segment]
  exact ⟨x,y,hSeg,by linarith only [he,hR]⟩

end
end Circumradius

#print axioms Circumradius.hausdorff_limit_of_fixed_perimeter_minimizers_is_segment

namespace Circumradius
open Set Filter Metric MeasureTheory
open scoped BigOperators InnerProductSpace Topology
noncomputable section

theorem minimumEnclosingRadius_translate_plane (K : Set ℂ) (t : ℂ) :
    minimumEnclosingRadius ((fun z=>t+z) '' K)=minimumEnclosingRadius K := by
  have hR (b : ℂ) : enclosingRadiusAt ((fun z=>t+z) '' K) (t+b)=enclosingRadiusAt K b := by
    unfold enclosingRadiusAt
    rw [image_image]
    congr 2
    funext z
    change ‖(t+z)-(t+b)‖=‖z-b‖
    rw [add_sub_add_left_eq_sub]
  unfold minimumEnclosingRadius
  congr 1
  ext r
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b-t,(hR (b-t)).symm.trans (by rw [show t+(b-t)=b by abel])⟩
  · rintro ⟨b,rfl⟩
    exact ⟨t+b,hR b⟩

theorem cauchyConvexPerimeter_translate_plane (K : Set ℂ) (hK : IsCompact K) (hN : K.Nonempty) (t : ℂ) :
    cauchyConvexPerimeter ((fun z=>t+z) '' K)=cauchyConvexPerimeter K := by
  have hW (θ : ℝ) : planarWidth ((fun z=>t+z) '' K) θ=planarWidth K θ := by
    let f := planarProjection θ
    let c := f t
    let S := f '' K
    have hS : IsCompact S := hK.image f.continuous
    have hNS : S.Nonempty := hN.image f
    have hM : Monotone (fun u:ℝ=>c+u) := fun _ _ h=>add_le_add_left h _
    have hu := hM.map_csSup_of_continuousAt (continuous_const.add continuous_id).continuousAt hNS hS.bddAbove
    have hl := hM.map_csInf_of_continuousAt (continuous_const.add continuous_id).continuousAt hNS hS.bddBelow
    simp only [id_eq] at hu hl
    have he : f '' ((fun z=>t+z) '' K)=(fun u:ℝ=>c+u) '' S := by
      rw [show S=f '' K from rfl,image_image,image_image]
      congr 1
      funext z
      exact map_add f t z
    unfold planarWidth
    change sSup (f '' ((fun z=>t+z) '' K))-sInf (f '' ((fun z=>t+z) '' K)) = sSup S-sInf S
    rw [he,← hu,← hl]
    ring
  unfold cauchyConvexPerimeter
  simp_rw [hW]

theorem hausdorff_limit_of_translated_fixed_perimeter_minimizers_is_segment
    (P : ℝ) (hP : 0<P) (Ω : ℕ→Set ℂ) (T : ℕ→ℂ)
    (hO : ∀ n,IsOpen (Ω n)) (hC : ∀ n,Convex ℝ (Ω n)) (hB : ∀ n,Bornology.IsBounded (Ω n))
    (hN : ∀ n,(Ω n).Nonempty) (hPΩ : ∀ n,cauchyConvexPerimeter (closure (Ω n))=P)
    (hμ : Tendsto (fun n=>sSup (admissibleLargestHessianParameters (Ω n))) atTop
      (𝓝 (4*Real.pi^2/P^2)))
    (K : Set ℂ) (hK : IsCompact K) (hNK : K.Nonempty)
    (hT : Tendsto (fun n=>hausdorffDist ((fun z=>T n+z) '' closure (Ω n)) K) atTop (𝓝 0)) :
    ∃ x y : ℂ, K=segment ℝ x y ∧ dist x y=P/2 := by
  let inc := fun n=>Homeomorph.addLeft (T n)
  let U := fun n=>inc n '' Ω n
  have hUO (n : ℕ) : IsOpen (U n) := (inc n).isOpenMap _ (hO n)
  have hUC (n : ℕ) : Convex ℝ (U n) := (hC n).vadd (T n)
  have hUN (n : ℕ) : (U n).Nonempty := (hN n).image (inc n)
  have hUCl (n : ℕ) : closure (U n)=(fun z=>T n+z) '' closure (Ω n) :=
    ((inc n).image_closure _).symm
  have hUB (n : ℕ) : Bornology.IsBounded (U n) := by
    apply Bornology.IsBounded.subset _ subset_closure
    rw [hUCl]
    exact (((hB n).isCompact_closure.image (inc n).continuous)).isBounded
  have hUP (n : ℕ) : cauchyConvexPerimeter (closure (U n))=P := by
    rw [hUCl,cauchyConvexPerimeter_translate_plane _ (hB n).isCompact_closure ((hN n).mono subset_closure),hPΩ]
  have hRΩ (n : ℕ) : minimumEnclosingRadius (closure (U n))=
      minimumEnclosingRadius (closure (Ω n)) := by
    rw [hUCl,minimumEnclosingRadius_translate_plane]
  have hEq (n : ℕ) : sSup (admissibleLargestHessianParameters (U n))=
      sSup (admissibleLargestHessianParameters (Ω n)) := by
    obtain ⟨b,hb,hμb⟩ := largest_hessian_principal_eigenvalue_eq_circumradius (U n) (hUO n) (hUC n) (hUB n) (hUN n)
    obtain ⟨c,hc,hμc⟩ := largest_hessian_principal_eigenvalue_eq_circumradius (Ω n) (hO n) (hC n) (hB n) (hN n)
    have heB := minimumEnclosingRadius_eq_of_minimizer (closure (U n)) (hUB n).isCompact_closure
      ((hUN n).mono subset_closure) b hb
    have heC := minimumEnclosingRadius_eq_of_minimizer (closure (Ω n)) (hB n).isCompact_closure
      ((hN n).mono subset_closure) c hc
    rw [hμb,hμc,← heB,← heC,hRΩ]
  exact hausdorff_limit_of_fixed_perimeter_minimizers_is_segment P hP U hUO hUC hUB hUN hUP
    (by simpa only [hEq] using hμ) K hK hNK (by simpa only [hUCl] using hT)

end
end Circumradius

#print axioms Circumradius.hausdorff_limit_of_translated_fixed_perimeter_minimizers_is_segment
