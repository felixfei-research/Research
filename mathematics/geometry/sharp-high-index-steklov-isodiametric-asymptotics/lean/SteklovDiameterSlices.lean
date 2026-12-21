import SteklovGraphBoundary
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Bounded

/-!
Actual normalized convex Euclidean bodies and their vertical sections.
Both distinguished points belong to the body, Euclidean diameter is at
most one, and the default central segment is a consequence of convexity.
-/
noncomputable section
open Set Metric MeasureTheory
open scoped BigOperators

namespace SharpSteklov

def planeCart (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

theorem planeCart_x (x y : ℝ) : euclideanX (planeCart x y) = x := rfl
theorem planeCart_y (x y : ℝ) : euclideanY (planeCart x y) = y := rfl

theorem planeCart_reconstruct (z : Plane) : planeCart (euclideanX z) (euclideanY z) = z := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext i
  fin_cases i <;> rfl

theorem continuous_planeCart_y (x : ℝ) : Continuous (planeCart x) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_id

theorem euclideanY_lipschitz : LipschitzWith 1 euclideanY := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simpa only [euclideanY,dist_eq_norm,NNReal.coe_one,one_mul,PiLp.sub_apply] using
    (PiLp.norm_apply_le (u-v) (1 : Fin 2))

theorem planeCart_dist_sq (x y u v : ℝ) :
    dist (planeCart x y) (planeCart u v)^2 = (x-u)^2+(y-v)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp [planeCart,PiLp.toLp_apply,Real.dist_eq,sq_abs]

theorem planeCart_affine {x x' y y' a b : ℝ} :
    planeCart (a*x+b*x') (a*y+b*y') =
      a • planeCart x y + b • planeCart x' y' := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext i
  change (planeCart (a*x+b*x') (a*y+b*y')) i =
      (a • planeCart x y + b • planeCart x' y') i
  fin_cases i <;> simp [planeCart,PiLp.toLp_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]

structure DiameterAlignedBody where
  carrier : Set Plane
  compact : IsCompact carrier
  convex : Convex ℝ carrier
  solid : (interior carrier).Nonempty
  left_point : planeCart 0 0 ∈ carrier
  right_point : planeCart 1 0 ∈ carrier
  diameter_le_one : Metric.diam carrier ≤ 1

namespace DiameterAlignedBody

variable (K : DiameterAlignedBody)

theorem diam_dist_bound {p q : Plane} (hp : p ∈ K.carrier) (hq : q ∈ K.carrier) :
    dist p q ≤ 1 := (Metric.dist_le_diam_of_mem K.compact.isBounded hp hq).trans K.diameter_le_one

theorem x_mem_unit {z : Plane} (hz : z ∈ K.carrier) : euclideanX z ∈ Icc 0 1 := by
  have h₀ := (euclideanX_lipschitz.dist_le_mul z (planeCart 0 0)).trans
    (by simpa only [NNReal.coe_one,one_mul] using K.diam_dist_bound hz K.left_point)
  have h₁ := (euclideanX_lipschitz.dist_le_mul z (planeCart 1 0)).trans
    (by simpa only [NNReal.coe_one,one_mul] using K.diam_dist_bound hz K.right_point)
  rw [planeCart_x,Real.dist_eq,sub_zero] at h₀
  rw [planeCart_x,Real.dist_eq] at h₁
  exact ⟨by linarith [(abs_le.mp h₁).1],(abs_le.mp h₀).2⟩

theorem y_mem_unit {z : Plane} (hz : z ∈ K.carrier) : euclideanY z ∈ Icc (-1) 1 := by
  have h₀ := (euclideanY_lipschitz.dist_le_mul z (planeCart 0 0)).trans
    (by simpa only [NNReal.coe_one,one_mul] using K.diam_dist_bound hz K.left_point)
  rw [planeCart_y,Real.dist_eq,sub_zero] at h₀
  exact abs_le.mp h₀

theorem segment_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : planeCart x 0 ∈ K.carrier := by
  have h := K.convex K.left_point K.right_point (sub_nonneg.mpr hx.2) hx.1
    (show (1-x)+x=1 by ring)
  rw [← planeCart_affine] at h
  simpa using h

def verticalSection (x : ℝ) : Set ℝ := {y | planeCart x y ∈ K.carrier}
def roof (x : ℝ) : ℝ := sSup (K.verticalSection x)
def floor (x : ℝ) : ℝ := sInf (K.verticalSection x)
def width (x : ℝ) : ℝ := K.roof x-K.floor x

theorem section_isCompact (x : ℝ) : IsCompact (K.verticalSection x) := by
  apply isCompact_Icc.of_isClosed_subset
  · exact K.compact.isClosed.preimage (continuous_planeCart_y x)
  · intro y hy
    exact K.y_mem_unit hy

theorem section_nonempty {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (K.verticalSection x).Nonempty := ⟨0,K.segment_mem hx⟩

theorem roof_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : K.roof x ∈ K.verticalSection x :=
  (K.section_isCompact x).sSup_mem (K.section_nonempty hx)

theorem floor_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : K.floor x ∈ K.verticalSection x :=
  (K.section_isCompact x).sInf_mem (K.section_nonempty hx)

theorem le_roof {x y : ℝ} (hy : y ∈ K.verticalSection x) : y ≤ K.roof x :=
  le_csSup (K.section_isCompact x).bddAbove hy

theorem floor_le {x y : ℝ} (hy : y ∈ K.verticalSection x) : K.floor x ≤ y :=
  csInf_le (K.section_isCompact x).bddBelow hy

theorem roof_concave : ConcaveOn ℝ (Icc (0 : ℝ) 1) K.roof := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  apply K.le_roof
  change planeCart (a*x+b*y) (a*K.roof x+b*K.roof y) ∈ K.carrier
  rw [planeCart_affine]
  exact K.convex (K.roof_mem hx) (K.roof_mem hy) ha hb hab

theorem floor_convex : ConvexOn ℝ (Icc (0 : ℝ) 1) K.floor := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  apply K.floor_le
  change planeCart (a*x+b*y) (a*K.floor x+b*K.floor y) ∈ K.carrier
  rw [planeCart_affine]
  exact K.convex (K.floor_mem hx) (K.floor_mem hy) ha hb hab

theorem width_concave : ConcaveOn ℝ (Icc (0 : ℝ) 1) K.width :=
  by simpa only [width,sub_eq_add_neg,Pi.add_apply,Pi.neg_apply] using
    K.roof_concave.add K.floor_convex.neg

theorem section_ends_zero {x : ℝ} (hx : x = 0 ∨ x = 1) {y : ℝ}
    (hy : y ∈ K.verticalSection x) : y = 0 := by
  rcases hx with rfl|rfl
  · have h := K.diam_dist_bound hy K.right_point
    have h' : (dist (planeCart 0 y) (planeCart 1 0))^2 ≤ (1 : ℝ)^2 :=
      (sq_le_sq₀ dist_nonneg zero_le_one).mpr h
    rw [planeCart_dist_sq] at h'
    by_contra hn
    nlinarith [sq_pos_of_ne_zero hn]
  · have h := K.diam_dist_bound hy K.left_point
    have h' : (dist (planeCart 1 y) (planeCart 0 0))^2 ≤ (1 : ℝ)^2 :=
      (sq_le_sq₀ dist_nonneg zero_le_one).mpr h
    rw [planeCart_dist_sq] at h'
    by_contra hn
    nlinarith [sq_pos_of_ne_zero hn]

theorem width_endpoints : K.width 0 = 0 ∧ K.width 1 = 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  simp [width,K.section_ends_zero (Or.inl rfl) (K.roof_mem h0),
    K.section_ends_zero (Or.inl rfl) (K.floor_mem h0),K.section_ends_zero (Or.inr rfl) (K.roof_mem h1),
    K.section_ends_zero (Or.inr rfl) (K.floor_mem h1)]

def verticalPairs : Set (Plane × Plane) := (K.carrier ×ˢ K.carrier) ∩
  {p | euclideanX p.1 = euclideanX p.2}

theorem verticalPairs_compact : IsCompact K.verticalPairs := by
  apply (K.compact.prod K.compact).inter_right
  exact isClosed_eq (euclideanX_lipschitz.continuous.comp continuous_fst)
    (euclideanX_lipschitz.continuous.comp continuous_snd)

theorem width_attains_max : ∃ x₀ ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, K.width x ≤ K.width x₀ := by
  let f (p : Plane × Plane) : ℝ := euclideanY p.1-euclideanY p.2
  have hF : Continuous f := (euclideanY_lipschitz.continuous.comp continuous_fst).sub
    (euclideanY_lipschitz.continuous.comp continuous_snd)
  have hNonempty : K.verticalPairs.Nonempty :=
    ⟨(planeCart 0 0,planeCart 0 0),⟨⟨K.left_point,K.left_point⟩,rfl⟩⟩
  obtain ⟨p,hp,hmax⟩ := K.verticalPairs_compact.exists_isMaxOn hNonempty hF.continuousOn
  let x₀ := euclideanX p.1
  have hp2 : euclideanX p.2 = x₀ := hp.2.symm
  have hpA : euclideanY p.1 ∈ K.verticalSection x₀ := by
    change planeCart (euclideanX p.1) (euclideanY p.1) ∈ K.carrier
    rw [planeCart_reconstruct]
    exact hp.1.1
  have hpB : euclideanY p.2 ∈ K.verticalSection x₀ := by
    change planeCart x₀ (euclideanY p.2) ∈ K.carrier
    rw [← hp2,planeCart_reconstruct]
    exact hp.1.2
  refine ⟨x₀,K.x_mem_unit hp.1.1,?_⟩
  intro x hx
  let q : Plane × Plane := (planeCart x (K.roof x),planeCart x (K.floor x))
  have hq : q ∈ K.verticalPairs := ⟨⟨K.roof_mem hx,K.floor_mem hx⟩,rfl⟩
  calc
    K.width x = f q := rfl
    _ ≤ f p := hmax hq
    _ ≤ K.width x₀ := sub_le_sub (K.le_roof hpA) (K.floor_le hpB)

theorem width_positive_somewhere : ∃ x ∈ Icc (0 : ℝ) 1, 0 < K.width x := by
  obtain ⟨p,hp⟩ := K.solid
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let x := euclideanX p
  let y := euclideanY p
  have hy : y ∈ K.verticalSection x := by
    change planeCart (euclideanX p) (euclideanY p) ∈ K.carrier
    rw [planeCart_reconstruct]
    exact interior_subset hp
  have ht : y+d/2 ∈ K.verticalSection x := by
    apply hball
    rw [Metric.mem_ball]
    by_contra h
    have he : d^2 ≤ dist (planeCart x (y+d/2)) p ^ 2 :=
      (sq_le_sq₀ hd.le dist_nonneg).mpr (le_of_not_gt h)
    have hp' : planeCart x y = p := planeCart_reconstruct p
    rw [← hp',planeCart_dist_sq] at he
    nlinarith [sq_pos_of_pos hd]
  exact ⟨x,K.x_mem_unit (interior_subset hp),by
    unfold width
    linarith [K.le_roof ht,K.floor_le hy]⟩

theorem positive_max_width : ∃ x₀ ∈ Icc (0 : ℝ) 1,
    0 < K.width x₀ ∧ ∀ x ∈ Icc (0 : ℝ) 1, K.width x ≤ K.width x₀ := by
  obtain ⟨x₀,hx₀,hmax⟩ := K.width_attains_max
  obtain ⟨x,hx,hpos⟩ := K.width_positive_somewhere
  exact ⟨x₀,hx₀,hpos.trans_le (hmax x hx),hmax⟩

end DiameterAlignedBody

#print axioms DiameterAlignedBody.width_concave
#print axioms DiameterAlignedBody.width_endpoints

end SharpSteklov
