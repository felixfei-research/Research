import SteklovActualCollarRotation
import SteklovConvexCellMeasure
import Mathlib.Analysis.Normed.MulAction

/-!
A real centered closed rectangle with all four physical sides, and its
explicit similarity carrying an opposite vertex pair to the normalized
diameter endpoints. This is the actual admissible convex body used for
sharp attainment, not a strip with artificial end conditions.
-/
noncomputable section
open Set Metric
open scoped Topology
namespace SharpSteklov

def physicalCenteredRectangle (a h : ℝ) : Set Plane :=
  {z | euclideanX z ∈ Icc (-a) a ∧ euclideanY z ∈ Icc (-h) h}

def physicalRectangleDiameter (a h : ℝ) : ℝ :=
  2*Real.sqrt (a^2+h^2)

theorem physicalRectangleDiameter_positive {a h : ℝ} (ha : 0<a) :
    0<physicalRectangleDiameter a h := by
  unfold physicalRectangleDiameter
  exact mul_pos (by norm_num) (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg h)))

private theorem physicalCenteredRectangle_compact (a h : ℝ) :
    IsCompact (physicalCenteredRectangle a h) := by
  have hC : Continuous (fun p : ℝ × ℝ => planeCart p.1 p.2) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have e : (fun p : ℝ × ℝ => planeCart p.1 p.2) '' (Icc (-a) a ×ˢ Icc (-h) h) =
      physicalCenteredRectangle a h := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp
    · intro hz
      exact ⟨(euclideanX z,euclideanY z),hz,planeCart_reconstruct z⟩
  rw [← e]
  exact (isCompact_Icc.prod isCompact_Icc).image hC

private theorem physicalCenteredRectangle_convex (a h : ℝ) :
    Convex ℝ (physicalCenteredRectangle a h) := by
  intro p hp q hq u v hu hv huv
  have x := (convex_Icc (-a) a) hp.1 hq.1 hu hv huv
  have y := (convex_Icc (-h) h) hp.2 hq.2 hu hv huv
  rw [← planeCart_reconstruct p,← planeCart_reconstruct q,← planeCart_affine]
  exact ⟨x,y⟩

private theorem physicalCenteredRectangle_solid {a h : ℝ} (ha : 0<a) (hh : 0<h) :
    (interior (physicalCenteredRectangle a h)).Nonempty := by
  let S := (euclideanX ⁻¹' Ioo (-a) a) ∩ (euclideanY ⁻¹' Ioo (-h) h)
  have hO : IsOpen S := (isOpen_Ioo.preimage euclideanX_lipschitz.continuous).inter
    (isOpen_Ioo.preimage euclideanY_lipschitz.continuous)
  have hInc : S ⊆ physicalCenteredRectangle a h :=
    fun _ hz => ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  have hZ : planeCart 0 0∈S := ⟨⟨neg_lt_zero.mpr ha,ha⟩,⟨neg_lt_zero.mpr hh,hh⟩⟩
  exact ⟨_,(interior_maximal hInc hO) hZ⟩

private theorem physical_rectangle_pair_dist_le_diameter {a h : ℝ} (ha : 0<a) (hh : 0<h)
    {p q : Plane} (hp : p ∈ physicalCenteredRectangle a h)
    (hq : q ∈ physicalCenteredRectangle a h) :
    dist p q≤physicalRectangleDiameter a h := by
  have hx : |euclideanX p-euclideanX q|≤2*a := abs_le.mpr
    ⟨by linarith only [hp.1.1,hq.1.2],by linarith only [hp.1.2,hq.1.1]⟩
  have hy : |euclideanY p-euclideanY q|≤2*h := abs_le.mpr
    ⟨by linarith only [hp.2.1,hq.2.2],by linarith only [hp.2.2,hq.2.1]⟩
  have hx₂ := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤2*a)).2 hx
  have hy₂ := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤2*h)).2 hy
  rw [sq_abs] at hx₂ hy₂
  apply (sq_le_sq₀ dist_nonneg (physicalRectangleDiameter_positive ha : 0<physicalRectangleDiameter a h).le).mp
  rw [← planeCart_reconstruct p,← planeCart_reconstruct q,planeCart_dist_sq]
  have hd : (physicalRectangleDiameter a h)^2=4*(a^2+h^2) := by
    unfold physicalRectangleDiameter
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    norm_num
  rw [hd]
  nlinarith only [hx₂,hy₂]

theorem physical_centered_rectangle_exact_diameter {a h : ℝ} (ha : 0<a) (hh : 0<h) :
    Metric.diam (physicalCenteredRectangle a h)=physicalRectangleDiameter a h := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (physicalRectangleDiameter_positive ha).le
    (fun _ hp _ hq => physical_rectangle_pair_dist_le_diameter ha hh hp hq)) ?_
  have hp : planeCart (-a) (-h) ∈ physicalCenteredRectangle a h :=
    ⟨⟨le_rfl,neg_le_self ha.le⟩,⟨le_rfl,neg_le_self hh.le⟩⟩
  have hq : planeCart a h ∈ physicalCenteredRectangle a h :=
    ⟨⟨neg_le_self ha.le,le_rfl⟩,⟨neg_le_self hh.le,le_rfl⟩⟩
  have hd := Metric.dist_le_diam_of_mem (physicalCenteredRectangle_compact a h).isBounded hp hq
  have he : dist (planeCart (-a) (-h)) (planeCart a h)=physicalRectangleDiameter a h := by
    apply (sq_eq_sq₀ dist_nonneg (physicalRectangleDiameter_positive ha).le).mp
    rw [planeCart_dist_sq,physicalRectangleDiameter,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  rwa [he] at hd

def physicalRectangleNormalize (a h : ℝ) (ha : 0<a) : Plane ≃ₜ Plane where
  toEquiv :=
    { toFun := fun z => (physicalRectangleDiameter a h)⁻¹ •
        actualCollarFrame (h/a) (z-planeCart (-a) (-h))
      invFun := fun z => (actualCollarFrame (h/a)).symm (physicalRectangleDiameter a h • z)+planeCart (-a) (-h)
      left_inv := fun z => by
        change (actualCollarFrame (h/a)).symm (physicalRectangleDiameter a h •
          ((physicalRectangleDiameter a h)⁻¹ • actualCollarFrame (h/a)
            (z-planeCart (-a) (-h))))+planeCart (-a) (-h)=z
        rw [smul_smul,mul_inv_cancel₀ (physicalRectangleDiameter_positive ha).ne',
          one_smul,LinearIsometryEquiv.symm_apply_apply,sub_add_cancel]
      right_inv := fun z => by
        change (physicalRectangleDiameter a h)⁻¹ • actualCollarFrame (h/a)
          (((actualCollarFrame (h/a)).symm (physicalRectangleDiameter a h • z)
            +planeCart (-a) (-h))-planeCart (-a) (-h))=z
        rw [add_sub_cancel_right,LinearIsometryEquiv.apply_symm_apply,smul_smul,
          inv_mul_cancel₀ (physicalRectangleDiameter_positive ha).ne',one_smul] }
  continuous_toFun := continuous_const.smul ((actualCollarFrame _).continuous.comp
    (continuous_id.sub continuous_const))
  continuous_invFun := ((actualCollarFrame _).symm.continuous.comp
    (continuous_const.smul continuous_id)).add continuous_const

private theorem planeCart_sub_coordinates (x y u v : ℝ) :
    planeCart x y-planeCart u v=planeCart (x-u) (y-v) := by
  simpa only [one_mul,neg_one_mul,one_smul,neg_one_smul,sub_eq_add_neg] using
    (@planeCart_affine x u y v 1 (-1)).symm

private theorem planeCart_smul_coordinates (c x y : ℝ) :
    c • planeCart x y=planeCart (c*x) (c*y) := by
  simpa only [zero_mul,add_zero,zero_smul] using
    (@planeCart_affine x 0 y 0 c 0).symm

private theorem normalization_preserves_convex_combo {a h : ℝ} (ha : 0<a)
    (u v : ℝ) (p q : Plane) (hUV : u+v=1) :
    physicalRectangleNormalize a h ha (u • p+v • q) =
      u • physicalRectangleNormalize a h ha p+v • physicalRectangleNormalize a h ha q := by
  let A := actualCollarFrame (h/a)
  let z := planeCart (-a) (-h)
  let D := physicalRectangleDiameter a h
  have hE : (u • p+v • q)-z = u • (p-z)+v • (q-z) := by
    rw [smul_sub,smul_sub]
    calc
      _ = u • p+v • q-(u+v) • z := by rw [hUV,one_smul]
      _ = _ := by rw [add_smul]; abel
  change D⁻¹ • A ((u • p+v • q)-z) = u • (D⁻¹ • A (p-z))+v • (D⁻¹ • A (q-z))
  rw [hE,map_add,map_smul,map_smul,smul_add,smul_comm D⁻¹ u,smul_comm D⁻¹ v]

private theorem normalization_left_vertex {a h : ℝ} (ha : 0<a) :
    physicalRectangleNormalize a h ha (planeCart (-a) (-h))=planeCart 0 0 := by
  change (physicalRectangleDiameter a h)⁻¹ • actualCollarFrame (h/a)
    (planeCart (-a) (-h)-planeCart (-a) (-h))=planeCart 0 0
  simpa only [sub_self,map_zero,smul_zero] using
    ((planeCart_reconstruct (0:Plane)).symm : (0:Plane)=planeCart 0 0)

private theorem normalization_right_vertex {a h : ℝ} (ha : 0<a) :
    physicalRectangleNormalize a h ha (planeCart a h)=planeCart 1 0 := by
  let s := h/a
  let N := Real.sqrt (1+s^2)
  let Q := Real.sqrt (a^2+h^2)
  have hQ : 0<Q := Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg h))
  have hN : 0<N := Real.sqrt_pos.2 (by positivity)
  have eQ : Q^2=a^2+h^2 := Real.sq_sqrt (by positivity)
  have eN : N^2=1+s^2 := Real.sq_sqrt (by positivity)
  have e : a*N=Q := by
    apply (sq_eq_sq₀ (mul_nonneg ha.le hN.le) hQ.le).mp
    rw [mul_pow,eN,eQ]
    dsimp only [s]
    field_simp [ha.ne'] <;> ring
  change (2*Q)⁻¹ • actualCollarFrame s (planeCart a h-planeCart (-a) (-h))=planeCart 1 0
  rw [planeCart_sub_coordinates,show a-(-a)=2*a by ring,show h-(-h)=2*h by ring]
  change (2*Q)⁻¹ • planeCart ((2*a+s*(2*h))/N) (((2*h)-s*(2*a))/N)=planeCart 1 0
  have hX : (2*a+s*(2*h))/N=2*Q := by
    apply (div_eq_iff hN.ne').2
    rw [← e]
    calc
      _ = 2*a*(1+s^2) := by dsimp only [s]; field_simp [ha.ne'] <;> ring
      _ = _ := by rw [← eN]; ring
  have hY : (2*h-s*(2*a))/N=0 := by
    have H : 2*h-s*(2*a)=0 := by dsimp only [s]; field_simp [ha.ne'] <;> ring
    rw [H,zero_div]
  rw [hX,hY,planeCart_smul_coordinates,mul_zero,inv_mul_cancel₀ (mul_pos (by norm_num) hQ).ne']

theorem physical_rectangle_normalized_distance {a h : ℝ} (ha : 0<a) (p q : Plane) :
    dist (physicalRectangleNormalize a h ha p) (physicalRectangleNormalize a h ha q)=
      dist p q/physicalRectangleDiameter a h := by
  change dist ((physicalRectangleDiameter a h)⁻¹ • actualCollarFrame (h/a) (p-planeCart (-a) (-h)))
    ((physicalRectangleDiameter a h)⁻¹ • actualCollarFrame (h/a) (q-planeCart (-a) (-h)))=_
  rw [dist_smul₀,(actualCollarFrame (h/a)).isometry.dist_eq,dist_sub_right,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (physicalRectangleDiameter_positive ha)),div_eq_mul_inv,mul_comm]

/-- The actual closed body of the diameter-normalized physical rectangle. -/
def physicalNormalizedRectangle (a h : ℝ) (ha : 0<a) (hh : 0<h) : DiameterAlignedBody where
  carrier := physicalRectangleNormalize a h ha '' physicalCenteredRectangle a h
  compact := (physicalCenteredRectangle_compact a h).image (physicalRectangleNormalize a h ha).continuous
  convex := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ u v hu hv hUV
    exact ⟨u • p+v • q,physicalCenteredRectangle_convex a h hp hq hu hv hUV,
      normalization_preserves_convex_combo ha u v p q hUV⟩
  solid := by
    rw [← (physicalRectangleNormalize a h ha).image_interior]
    exact (physicalCenteredRectangle_solid ha hh).image _
  left_point := ⟨planeCart (-a) (-h),⟨⟨le_rfl,neg_le_self ha.le⟩,⟨le_rfl,neg_le_self hh.le⟩⟩,
    normalization_left_vertex ha⟩
  right_point := ⟨planeCart a h,⟨⟨neg_le_self ha.le,le_rfl⟩,⟨neg_le_self hh.le,le_rfl⟩⟩,
    normalization_right_vertex ha⟩
  diameter_le_one := by
    apply Metric.diam_le_of_forall_dist_le zero_le_one
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    rw [physical_rectangle_normalized_distance ha,div_le_one (physicalRectangleDiameter_positive ha)]
    exact physical_rectangle_pair_dist_le_diameter ha hh hp hq

#print axioms physical_centered_rectangle_exact_diameter
#print axioms physicalNormalizedRectangle
end SharpSteklov
