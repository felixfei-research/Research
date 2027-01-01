import RobinBoundedThinLimitColumn
import SteklovDiameterTrim
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 950000
structure ConvexUnitColumn where
  carrier : Set Plane
  compact : IsCompact carrier
  convex : Convex ℝ carrier
  solid : (interior carrier).Nonempty
  left_point : planeCart 0 0∈carrier
  right_point : planeCart 1 0∈carrier
  x_mem_unit : ∀ {z : Plane},z∈carrier→euclideanX z∈Icc 0 1
  y_mem_unit : ∀ {z : Plane},z∈carrier→euclideanY z∈Icc (-1) 1
namespace ConvexUnitColumn
variable (K : ConvexUnitColumn)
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

theorem verticalSection_convex (x : ℝ) : Convex ℝ (K.verticalSection x) := by
  intro p hp q hq a b ha hb hab
  change planeCart x (a*p+b*q) ∈ K.carrier
  have h := K.convex hp hq ha hb hab
  rw [← planeCart_affine] at h
  have e : a*x+b*x=x := by rw [← add_mul, hab, one_mul]
  rwa [e] at h

theorem verticalSection_eq_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    K.verticalSection x = Icc (K.floor x) (K.roof x) := by
  refine Set.Subset.antisymm ?_ ?_
  · exact fun _ hy => ⟨K.floor_le hy,K.le_roof hy⟩
  · have hp := K.floor_mem hx
    have hq := K.roof_mem hx
    have e : segment ℝ (K.floor x) (K.roof x) = Icc (K.floor x) (K.roof x) :=
      segment_eq_Icc (K.floor_le hq)
    rw [← e]
    exact (K.verticalSection_convex x).segment_subset hp hq

theorem roof_nonnegative {x : ℝ} (hx : x∈Icc (0:ℝ) 1) : 0≤K.roof x:=K.le_roof (K.segment_mem hx)
theorem floor_nonpositive {x : ℝ} (hx : x∈Icc (0:ℝ) 1) : K.floor x≤0:=K.floor_le (K.segment_mem hx)
theorem roof_trim_lip {a : ℝ} (ha : 0<a) : LipschitzOnWith (1/a).toNNReal K.roof (Icc a (1-a)) := by
  apply nonnegative_concave_lipschitz_trim K.roof_concave (by norm_num) _ ha
  intro x hx
  exact ⟨K.roof_nonnegative hx,(K.y_mem_unit (K.roof_mem hx)).2⟩
theorem floor_trim_lip {a : ℝ} (ha : 0<a) : LipschitzOnWith (1/a).toNNReal K.floor (Icc a (1-a)) := by
  have H : LipschitzOnWith (1/a).toNNReal (fun x=> -K.floor x) (Icc a (1-a)) := by
    apply nonnegative_concave_lipschitz_trim K.floor_convex.neg (by norm_num) _ ha
    intro x hx
    change 0≤ -K.floor x ∧ -K.floor x≤1
    have h : -1≤K.floor x:=(K.y_mem_unit (K.floor_mem hx)).1
    exact ⟨neg_nonneg.mpr (K.floor_nonpositive hx),by linarith⟩
  have T : LipschitzOnWith (1/a).toNNReal (fun x=> -(-K.floor x)) (Icc a (1-a)):=H.neg
  simpa only [neg_neg] using T
theorem roof_continuousAt {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) : ContinuousAt K.roof x := by
  let e:=min x (1-x)/2
  have he:0<e:=div_pos (lt_min hx.1 (sub_pos.mpr hx.2)) (by norm_num)
  have hxE : e<x:=by dsimp [e];linarith [min_le_left x (1-x),hx.1]
  have hEx : x<1-e:=by dsimp [e];linarith [min_le_right x (1-x),hx.2]
  exact (K.roof_trim_lip he).continuousOn.continuousAt (mem_of_superset (Ioo_mem_nhds hxE hEx) Ioo_subset_Icc_self)
theorem floor_continuousAt {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) : ContinuousAt K.floor x := by
  let e:=min x (1-x)/2
  have he:0<e:=div_pos (lt_min hx.1 (sub_pos.mpr hx.2)) (by norm_num)
  have hxE : e<x:=by dsimp [e];linarith [min_le_left x (1-x),hx.1]
  have hEx : x<1-e:=by dsimp [e];linarith [min_le_right x (1-x),hx.2]
  exact (K.floor_trim_lip he).continuousOn.continuousAt (mem_of_superset (Ioo_mem_nhds hxE hEx) Ioo_subset_Icc_self)
end ConvexUnitColumn
#print axioms ConvexUnitColumn.width_concave
#print axioms ConvexUnitColumn.verticalSection_eq_Icc
#print axioms ConvexUnitColumn.roof_continuousAt
#print axioms ConvexUnitColumn.floor_continuousAt
end RobinFull
