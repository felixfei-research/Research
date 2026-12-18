import SylvesterApexFubini
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.Compact

open Set MeasureTheory
noncomputable section
namespace SylvesterTriangle

structure NormalBody where
  carrier : Set Plane
  height : ℝ
  height_pos : 0 < height
  compact : IsCompact carrier
  convex : Convex ℝ carrier
  normalized : volume carrier = 1
  heightBounds : carrier ⊆ cylinder height
  floor : ∀ x, (x,0) ∈ carrier ↔ x ∈ Icc 0 1
  top_attained : ∃ x, (x,height) ∈ carrier

namespace NormalBody
variable (K : NormalBody)
def slice (y : ℝ) : Set ℝ := {x | (x,y) ∈ K.carrier}

theorem slice_nonempty {y : ℝ} (hy : y ∈ Icc 0 K.height) : (K.slice y).Nonempty := by
  obtain ⟨x,hx⟩ := K.top_attained
  let q := y/K.height
  have hq : q ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hy.1 K.height_pos.le,(div_le_one K.height_pos).2 hy.2⟩
  have hA := (K.floor 0).mpr ⟨le_rfl,zero_le_one⟩
  have hp := K.convex hA hx (sub_nonneg.mpr hq.2) hq.1 (show 1-q+q=1 by ring)
  have he : q*K.height=y := div_mul_cancel₀ _ K.height_pos.ne'
  refine ⟨q*x,?_⟩
  change (q*x,y) ∈ K.carrier
  rw [← he]
  have hh : (1-q) • ((0,0):Plane)+q • (x,K.height)=(q*x,q*K.height) := by simp
  exact hh ▸ hp

theorem slice_compact (y : ℝ) : IsCompact (K.slice y) := by
  have hh : K.slice y = Prod.fst '' (K.carrier ∩ {p : Plane | p.2 = y}) := by
    ext t
    change (t,y) ∈ K.carrier ↔ _
    constructor
    · intro h
      exact ⟨(t,y),⟨h,rfl⟩,rfl⟩
    · rintro ⟨⟨u,v⟩, ⟨hh,hv⟩,hu⟩
      change v = y at hv
      change u = t at hu
      simpa [hu,hv] using hh
  rw [hh]
  exact (K.compact.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst

theorem slice_endpoints {y : ℝ} (hy : y ∈ Icc 0 K.height) :
    ∃ l r : ℝ, l ∈ K.slice y ∧ r ∈ K.slice y ∧ K.slice y = Icc l r := by
  obtain ⟨l,hl,hmin⟩ := (K.slice_compact y).exists_isMinOn (K.slice_nonempty hy) continuous_id.continuousOn
  obtain ⟨r,hr,hmax⟩ := (K.slice_compact y).exists_isMaxOn (K.slice_nonempty hy) continuous_id.continuousOn
  have hlr : l ≤ r := hmin hr
  refine ⟨l,r,hl,hr,Subset.antisymm (fun t ht => ⟨hmin ht,hmax ht⟩) ?_⟩
  intro t ht
  rcases hlr.eq_or_lt with he|hlt
  · have ht' : t=l := le_antisymm (he.symm ▸ ht.2) ht.1
    exact ht' ▸ hl
  · let q := (t-l)/(r-l)
    have hq : q ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hlt).le,
      (div_le_one (sub_pos.mpr hlt)).2 (by linarith [ht.2])⟩
    have hqEq : q*(r-l)=t-l := div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')
    have hMix := K.convex hl hr (sub_nonneg.mpr hq.2) hq.1 (show 1-q+q=1 by ring)
    have hEq : (1-q) • ((l,y):Plane)+q • (r,y)=(t,y) := by
      apply Prod.ext <;> simp <;> nlinarith
    change (t,y) ∈ K.carrier
    exact hEq ▸ hMix

def left (y : ℝ) : ℝ :=
  if h : y ∈ Icc 0 K.height then Classical.choose (K.slice_endpoints h) else 0

def right (y : ℝ) : ℝ :=
  if h : y ∈ Icc 0 K.height then Classical.choose (Classical.choose_spec (K.slice_endpoints h)) else 0

theorem endpoints {y : ℝ} (hy : y ∈ Icc 0 K.height) :
    K.left y ∈ K.slice y ∧ K.right y ∈ K.slice y ∧ K.slice y = Icc (K.left y) (K.right y) := by
  simp only [left,right,dif_pos hy]
  exact Classical.choose_spec (Classical.choose_spec (K.slice_endpoints hy))

def width (y : ℝ) : ℝ := K.right y-K.left y

theorem width_nonneg (y : ℝ) (hy : y ∈ Icc 0 K.height) : 0 ≤ K.width y := by
  apply sub_nonneg.mpr
  have h := (K.endpoints hy).1
  rw [(K.endpoints hy).2.2] at h
  exact h.2

theorem chord_endpoints {x y : ℝ} (hx : x ∈ Icc 0 K.height) (hy : y ∈ Icc 0 K.height)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    K.left (a*x+b*y) ≤ a*K.left x+b*K.left y ∧
      a*K.right x+b*K.right y ≤ K.right (a*x+b*y) := by
  have hw : a*x+b*y ∈ Icc 0 K.height := (convex_Icc 0 K.height) hx hy ha hb hab
  have hl := K.convex (K.endpoints hx).1 (K.endpoints hy).1 ha hb hab
  have hr := K.convex (K.endpoints hx).2.1 (K.endpoints hy).2.1 ha hb hab
  change a*K.left x+b*K.left y ∈ K.slice (a*x+b*y) at hl
  change a*K.right x+b*K.right y ∈ K.slice (a*x+b*y) at hr
  rw [(K.endpoints hw).2.2] at hl hr
  exact ⟨hl.1,hr.2⟩

theorem width_concave : ConcaveOn ℝ (Icc 0 K.height) K.width := by
  refine ⟨convex_Icc _ _,fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨hl,hr⟩ := K.chord_endpoints hx hy ha hb hab
  simp only [smul_eq_mul,width]
  nlinarith
end NormalBody
end SylvesterTriangle
