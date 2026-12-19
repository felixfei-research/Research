import RobinCapsuleDomain
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.StrictConvexSpace

open Set Filter Topology Metric
open scoped Pointwise

noncomputable section
namespace RobinCapsule

def axialCoordinate {d : ℕ} (x : Ambient d) : ℝ := (splitCoordinates d x).1

def transverseCoordinates {d : ℕ} (x : Ambient d) : CrossSection d :=
  (splitCoordinates d x).2

theorem axial_coordinate_eq {d : ℕ} (x : Ambient d) : axialCoordinate x=x 0 := rfl

theorem transverse_coordinate_eq {d : ℕ} (x : Ambient d) (j : Fin (d+1)) :
    transverseCoordinates x j=x j.succ := by
  change x ((0 : Fin (d+2)).succAbove j) = x j.succ
  rw [Fin.succAbove_zero]

theorem axial_axis (d : ℕ) (a : ℝ) : axialCoordinate (onAxis d a)=a := by
  simp [axial_coordinate_eq,onAxis,EuclideanSpace.single_apply]

theorem transverse_axis (d : ℕ) (a : ℝ) : transverseCoordinates (onAxis d a)=0 := by
  ext j
  rw [transverse_coordinate_eq]
  simp [onAxis,EuclideanSpace.single_apply,Fin.succ_ne_zero]

theorem norm_axial_transverse_sq {d : ℕ} (x : Ambient d) :
    ‖transverseCoordinates x‖^2+(axialCoordinate x)^2=‖x‖^2 :=
  splitCoordinates_norm d x

theorem transverse_remainder_norm {d : ℕ} (x : Ambient d) :
    ‖x-onAxis d (axialCoordinate x)‖=‖transverseCoordinates x‖ := by
  let x' := x-onAxis d (axialCoordinate x)
  have hx : axialCoordinate x'=0 := by
    simp [x',axial_coordinate_eq,onAxis,EuclideanSpace.single_apply]
  have hy : transverseCoordinates x'=transverseCoordinates x := by
    ext j
    simp [x',transverse_coordinate_eq,onAxis,EuclideanSpace.single_apply,Fin.succ_ne_zero]
  have hn := norm_axial_transverse_sq x'
  rw [hx,hy,zero_pow (by decide : 2 ≠ 0),add_zero] at hn
  nlinarith [norm_nonneg (transverseCoordinates x),norm_nonneg x']

def axialSegment (d : ℕ) (s : ℝ) : Set (Ambient d) :=
  onAxis d '' Icc (-s) s

def ellipsoid (d : ℕ) (s δ : ℝ) : Set (Ambient d) :=
  {x | (axialCoordinate x/s)^2+(‖transverseCoordinates x‖/δ)^2≤1}

def roundedCapsule (d : ℕ) (s ε δ : ℝ) : Set (Ambient d) :=
  ellipsoid d s δ + ball 0 ε

theorem axis_segment_subset_ellipsoid (d : ℕ) {s δ : ℝ} (hs : 0<s) :
    axialSegment d s ⊆ ellipsoid d s δ := by
  rintro _ ⟨a,ha,rfl⟩
  change (axialCoordinate (onAxis d a)/s)^2+(‖transverseCoordinates (onAxis d a)‖/δ)^2≤1
  rw [axial_axis,transverse_axis,norm_zero,zero_div,zero_pow (by decide : 2≠0),add_zero]
  have h : |a|≤s := abs_le.mpr ha
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h'
  rw [div_pow,div_le_one (by positivity)]
  exact h'

theorem ellipsoid_axial_bounds {d : ℕ} {s δ : ℝ} (hs : 0<s) (hδ : 0<δ)
    {x : Ambient d} (hx : x∈ellipsoid d s δ) :
    |axialCoordinate x|≤s ∧ ‖transverseCoordinates x‖≤δ := by
  change (axialCoordinate x/s)^2+(‖transverseCoordinates x‖/δ)^2≤1 at hx
  have h1 : (axialCoordinate x/s)^2≤1 := by nlinarith [sq_nonneg (‖transverseCoordinates x‖/δ)]
  have h2 : (‖transverseCoordinates x‖/δ)^2≤1 := by nlinarith [sq_nonneg (axialCoordinate x/s)]
  have h1' : (axialCoordinate x)^2≤s^2 := by
    rw [div_pow,div_le_one (by positivity)] at h1
    exact h1
  have h2' : ‖transverseCoordinates x‖^2≤δ^2 := by
    rw [div_pow,div_le_one (by positivity)] at h2
    exact h2
  exact ⟨by nlinarith [sq_abs (axialCoordinate x),abs_nonneg (axialCoordinate x)],
    by nlinarith [norm_nonneg (transverseCoordinates x)]⟩

theorem ellipsoid_subset_capsule_shell (d : ℕ) {s δ : ℝ} (hs : 0<s) (hδ : 0<δ) :
    ellipsoid d s δ ⊆ axialSegment d s + closedBall 0 δ := by
  intro x hx
  obtain ⟨ha,ht⟩ := ellipsoid_axial_bounds hs hδ hx
  refine ⟨onAxis d (axialCoordinate x), ⟨_,abs_le.mp ha,rfl⟩,x-onAxis d (axialCoordinate x), ?_,?_⟩
  · rw [mem_closedBall,dist_zero_right,transverse_remainder_norm]
    exact ht
  · simp only
    abel

theorem rounded_capsule_sandwich (d : ℕ) {s ε δ : ℝ} (hs : 0<s) (hε : 0<ε) (hδ : 0<δ) :
    actualCapsule d (2*(s+ε)) ε ⊆ roundedCapsule d s ε δ ∧
      roundedCapsule d s ε δ ⊆ (1+δ/ε) • actualCapsule d (2*(s+ε)) ε := by
  have hsD : 2*(s+ε)/2-ε=s := by ring
  have hEq : actualCapsule d (2*(s+ε)) ε = axialSegment d s + ball 0 ε := by
    unfold actualCapsule axialSegment
    rw [hsD]
  rw [hEq]
  constructor
  · exact Set.add_subset_add (axis_segment_subset_ellipsoid d hs) subset_rfl
  · rintro _ ⟨x,hx,u,hu,rfl⟩
    obtain ⟨_,⟨a,ha,rfl⟩,v,hv,rfl⟩ := ellipsoid_subset_capsule_shell d hs hδ hx
    let t := 1+δ/ε
    have ht : 0<t := by unfold t; positivity
    have ht1 : 1≤t := by unfold t; linarith [div_pos hδ hε]
    have hA : a/t ∈ Icc (-s) s := by
      apply abs_le.mp
      rw [abs_div,abs_of_pos ht]
      exact ((div_le_iff₀ ht).mpr ((abs_le.mpr ha).trans
        (by nlinarith [mul_le_mul_of_nonneg_right ht1 hs.le])))
    have hB : t⁻¹ • (v+u) ∈ ball (0 : Ambient d) ε := by
      have hu' : ‖u‖<ε := by simpa [mem_ball,dist_zero_right] using hu
      have hv' : ‖v‖≤δ := by simpa [mem_closedBall,dist_zero_right] using hv
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
      rw [← div_eq_inv_mul]
      apply (div_lt_iff₀ ht).mpr
      have h : ε*t=ε+δ := by unfold t; field_simp
      rw [h]
      exact (norm_add_le v u).trans_lt (by linarith)
    refine ⟨onAxis d (a/t)+t⁻¹ • (v+u),⟨onAxis d (a/t),⟨_,hA,rfl⟩,_,hB,rfl⟩,?_⟩
    have hsAxis (c b : ℝ) : c • onAxis d b=onAxis d (c*b) := by
      ext i
      simp [onAxis,EuclideanSpace.single_apply,PiLp.smul_apply]
    change t • (onAxis d (a/t)+t⁻¹ • (v+u)) = onAxis d a+v+u
    rw [smul_add,hsAxis,smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
    have h : t*(a/t)=a := by field_simp
    rw [h]
    abel

#print axioms rounded_capsule_sandwich

theorem ellipsoid_subset_axial_radius (d : ℕ) {s δ : ℝ}
    (hs : 0<s) (hδ : 0<δ) (hds : δ≤s) :
    ellipsoid d s δ ⊆ closedBall 0 s := by
  intro x hx
  change (axialCoordinate x/s)^2+(‖transverseCoordinates x‖/δ)^2≤1 at hx
  rw [mem_closedBall,dist_zero_right]
  have hh := norm_axial_transverse_sq x
  have htrans : ‖transverseCoordinates x‖^2 ≤
      s^2*(‖transverseCoordinates x‖/δ)^2 := by
    calc
      _ = δ^2*(‖transverseCoordinates x‖/δ)^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hds 2) (sq_nonneg _)
  have hax : (axialCoordinate x)^2=s^2*(axialCoordinate x/s)^2 := by field_simp
  have hsq := mul_le_mul_of_nonneg_left hx (sq_nonneg s)
  nlinarith [norm_nonneg x]

theorem rounded_capsule_exact_fixed_diameter (d : ℕ) {s ε δ : ℝ}
    (hs : 0<s) (hε : 0<ε) (hδ : 0<δ) (hds : δ≤s) :
    Metric.diam (roundedCapsule d s ε δ)=2*(s+ε) := by
  have hsub : roundedCapsule d s ε δ ⊆ ball 0 (s+ε) := by
    rintro _ ⟨x,hx,u,hu,rfl⟩
    have hx' := ellipsoid_subset_axial_radius d hs hδ hds hx
    have he : ‖x‖≤s := by simpa [mem_closedBall,dist_zero_right] using hx'
    have hf : ‖u‖<ε := by simpa [mem_ball,dist_zero_right] using hu
    rw [mem_ball,dist_zero_right]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hu : Metric.diam (roundedCapsule d s ε δ)≤2*(s+ε) :=
    (Metric.diam_mono hsub Metric.isBounded_ball).trans (Metric.diam_ball (by positivity))
  have hL := Metric.diam_mono (rounded_capsule_sandwich d hs hε hδ).1 (Metric.isBounded_ball.subset hsub)
  rw [actual_capsule_fixed_diameter _ hε (by linarith [hs.le])] at hL
  exact le_antisymm hu hL

def squashMap (d : ℕ) (s δ : ℝ) : Ambient d →ₗ[ℝ] Ambient d where
  toFun x := WithLp.toLp 2 (fun j => x j / (if j = 0 then s else δ))
  map_add' x y := by
    ext j
    change (x j+y j)/(if j=0 then s else δ)=_
    rw [add_div]
    rfl
  map_smul' c x := by
    ext j
    change (c*x j)/(if j=0 then s else δ)=c*(x j/(if j=0 then s else δ))
    ring

theorem squashMap_injective {d : ℕ} {s δ : ℝ} (hs : 0<s) (hδ : 0<δ) :
    Function.Injective (squashMap d s δ) := by
  intro x y h
  ext j
  have hj := congrArg (fun w : Ambient d => w j) h
  change x j / (if j=0 then s else δ) = y j / (if j=0 then s else δ) at hj
  exact (div_left_inj' (by split <;> positivity : (if j=0 then s else δ) ≠ 0)).mp hj

@[simp] theorem squash_map_coordinate {d : ℕ} (s δ : ℝ) (x : Ambient d) (j : Fin (d+2)) :
    squashMap d s δ x j = x j/(if j=0 then s else δ) := rfl

theorem squash_axial {d : ℕ} (s δ : ℝ) (x : Ambient d) :
    axialCoordinate (squashMap d s δ x) = axialCoordinate x/s := by
  simp only [axial_coordinate_eq,squash_map_coordinate,if_true]

theorem squash_transverse {d : ℕ} (s δ : ℝ) (x : Ambient d) :
    transverseCoordinates (squashMap d s δ x) = δ⁻¹ • transverseCoordinates x := by
  ext j
  simp only [transverse_coordinate_eq,PiLp.smul_apply,squash_map_coordinate,
    if_neg (Fin.succ_ne_zero j),div_eq_inv_mul,smul_eq_mul]

theorem ellipsoid_eq_preimage {d : ℕ} {s δ : ℝ} (hδ : 0<δ) :
    ellipsoid d s δ = (fun x : Ambient d => squashMap d s δ x) ⁻¹' closedBall (0 : Ambient d) (1 : ℝ) := by
  apply Set.ext
  intro x
  let q := ‖squashMap d s δ x‖
  have hn := norm_axial_transverse_sq (squashMap d s δ x)
  have hb : ‖transverseCoordinates (squashMap d s δ x)‖ = ‖transverseCoordinates x‖/δ := by
    rw [squash_transverse,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),div_eq_inv_mul]
  rw [squash_axial,hb] at hn
  have hEq : (axialCoordinate x/s)^2+(‖transverseCoordinates x‖/δ)^2=q^2 :=
    (add_comm _ _).trans hn
  simp only [ellipsoid,Set.mem_setOf_eq,Set.mem_preimage,mem_closedBall,dist_zero_right]
  rw [hEq]
  change q^2≤1 ↔ q≤1
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge h) (by nlinarith [sq_nonneg (q-1)])
  · intro h
    exact (pow_le_pow_left₀ (show 0≤q from norm_nonneg _) h 2).trans_eq (one_pow _)

theorem ellipsoid_strictly_convex {d : ℕ} {s δ : ℝ} (hs : 0<s) (hδ : 0<δ) :
    StrictConvex ℝ (ellipsoid d s δ) := by
  rw [ellipsoid_eq_preimage hδ]
  exact (strictConvex_closedBall ℝ (0 : Ambient d) 1).linear_preimage _
    (squashMap d s δ).continuous_of_finiteDimensional (squashMap_injective hs hδ)

theorem rounded_capsule_strictly_convex_closure {d : ℕ} {s ε δ : ℝ}
    (hs : 0<s) (hε : 0<ε) (hδ : 0<δ) (hds : δ≤s) :
    StrictConvex ℝ (closure (roundedCapsule d s ε δ)) := by
  have hcompact : IsCompact (ellipsoid d s δ) := by
    have hclosed : IsClosed (ellipsoid d s δ) := by
      rw [ellipsoid_eq_preimage hδ]
      exact isClosed_closedBall.preimage (squashMap d s δ).continuous_of_finiteDimensional
    exact (isCompact_closedBall (0 : Ambient d) s).of_isClosed_subset hclosed
      (ellipsoid_subset_axial_radius d hs hδ hds)
  have he : closure (roundedCapsule d s ε δ) = ellipsoid d s δ + closedBall 0 ε := by
    apply Subset.antisymm
    · apply closure_minimal (Set.add_subset_add subset_rfl ball_subset_closedBall)
      exact (hcompact.add (isCompact_closedBall 0 ε)).isClosed
    · rintro _ ⟨x,hx,y,hy,rfl⟩
      have hY : y∈closure (ball (0 : Ambient d) ε) := by rwa [closure_ball _ hε.ne']
      have hIn : (fun p : Ambient d => x+p) '' ball 0 ε ⊆ roundedCapsule d s ε δ := by
        rintro _ ⟨v,hv,rfl⟩
        exact ⟨x,hx,v,hv,rfl⟩
      exact closure_mono hIn ((image_closure_subset_closure_image (continuous_const.add continuous_id))
        ⟨y,hY,rfl⟩)
  rw [he]
  exact (ellipsoid_strictly_convex hs hδ).add (strictConvex_closedBall ℝ _ _)

theorem capsule_contains_center_ball (d : ℕ) {s ε : ℝ} (hs : 0<s) :
    ball (0 : Ambient d) ε ⊆ actualCapsule d (2*(s+ε)) ε := by
  intro x hx
  have he : 2*(s+ε)/2-ε=s := by ring
  unfold actualCapsule
  rw [he]
  exact ⟨onAxis d 0,⟨0,⟨by linarith,hs.le⟩,rfl⟩,x,hx,by simp [onAxis]⟩

theorem rounded_capsule_gauge_tendsto {d : ℕ} {s ε : ℝ} (hs : 0<s) (hε : 0<ε)
    (δ : ℕ→ℝ) (hδ : ∀ n, 0<δ n) (hlim : Tendsto δ atTop (𝓝 0)) (x : Ambient d) :
    Tendsto (fun n => gauge (roundedCapsule d s ε (δ n)) x) atTop
      (𝓝 (gauge (actualCapsule d (2*(s+ε)) ε) x)) := by
  let B := actualCapsule d (2*(s+ε)) ε
  have ha : Absorbent ℝ B := (absorbent_nhds_zero (Metric.ball_mem_nhds 0 hε)).mono
    (capsule_contains_center_ball d hs)
  have hsqueeze (n : ℕ) :
      (1+δ n/ε)⁻¹ * gauge B x ≤ gauge (roundedCapsule d s ε (δ n)) x ∧
      gauge (roundedCapsule d s ε (δ n)) x ≤ gauge B x := by
    have hin := rounded_capsule_sandwich d hs hε (hδ n)
    have htm : 0<1+δ n/ε := add_pos zero_lt_one (div_pos (hδ n) hε)
    have a1 := gauge_mono ha hin.1 x
    have a2 := gauge_mono (ha.mono hin.1) hin.2 x
    rw [gauge_smul_left_of_nonneg htm.le] at a2
    exact ⟨a2,a1⟩
  have ht := ((hlim.div_const ε).const_add 1)
  simp only [zero_div,add_zero] at ht
  have hl := (ht.inv₀ one_ne_zero).mul_const (gauge B x)
  simp only [inv_one,one_mul] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => (hsqueeze n).1) (fun n => (hsqueeze n).2)

#print axioms rounded_capsule_exact_fixed_diameter
end RobinCapsule
