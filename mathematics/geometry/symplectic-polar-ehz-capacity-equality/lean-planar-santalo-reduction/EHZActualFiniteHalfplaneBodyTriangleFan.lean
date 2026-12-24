import EHZPlanarTriangleFanLebesgueArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

noncomputable section
open Set MeasureTheory Function
open scoped BigOperators
namespace EHZQuarterTurn

def planarHalfplaneBody {ι : Type*} (n : ι → RealPlane) (h : ι → ℝ) : Set RealPlane :=
  {p | ∀ i, planeDot (n i) p ≤ h i}

def planarHalfplaneFace {ι : Type*} (n : ι → RealPlane) (h : ι → ℝ) (i : ι) :
    Set RealPlane := {p | p ∈ planarHalfplaneBody n h ∧ planeDot (n i) p = h i}

theorem planeDot_smul_right (n p : RealPlane) (a : ℝ) :
    planeDot n (a • p) = a * planeDot n p := by
  change n.1 * (a * p.1) + n.2 * (a * p.2) = a * (n.1 * p.1 + n.2 * p.2)
  ring

theorem planeDot_sub_smul_left (a b : ℝ) (u v p : RealPlane) :
    planeDot (a • u - b • v) p = a * planeDot u p - b * planeDot v p := by
  change (a * u.1 - b * v.1) * p.1 + (a * u.2 - b * v.2) * p.2 =
    a * (u.1 * p.1 + u.2 * p.2) - b * (v.1 * p.1 + v.2 * p.2)
  ring

/-- Exact union of actual rays over actual support faces. The finite
maximum of normalized positive directional values yields a boundary point. -/
theorem planarHalfplaneBody_eq_union_actual_fans {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → RealPlane) (h : ι → ℝ) (hh : ∀ i, 0 < h i)
    (hpositive : ∀ p : RealPlane, p ≠ 0 → ∃ i, 0 < planeDot (n i) p)
    (hface : ∀ i, (planarHalfplaneFace n h i).Nonempty) :
    planarHalfplaneBody n h = ⋃ i, planarRadialFan (planarHalfplaneFace n h i) := by
  classical
  ext p
  constructor
  · intro hp
    by_cases h0 : p = 0
    · subst p
      let i : ι := Classical.choice inferInstance
      obtain ⟨q, hq⟩ := hface i
      exact mem_iUnion.mpr ⟨i, 0, ⟨le_rfl, zero_le_one⟩, q, hq, (zero_smul ℝ q).symm⟩
    obtain ⟨j, hj⟩ := hpositive p h0
    let F : ι → ℝ := fun i => planeDot (n i) p / h i
    obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
    let r : ℝ := F i
    have hr : 0 < r := (div_pos hj (hh j)).trans_le (hmax j (Finset.mem_univ _))
    have hr1 : r ≤ 1 := (div_le_one (hh i)).mpr (hp i)
    let q : RealPlane := r⁻¹ • p
    have hnorm (k : ι) : planeDot (n k) p ≤ r * h k :=
      (div_le_iff₀ (hh k)).mp (hmax k (Finset.mem_univ _))
    have hqP : q ∈ planarHalfplaneBody n h := by
      intro k
      change planeDot (n k) (r⁻¹ • p) ≤ h k
      rw [planeDot_smul_right]
      calc
        _ ≤ r⁻¹ * (r * h k) := mul_le_mul_of_nonneg_left (hnorm k) (inv_pos.mpr hr).le
        _ = h k := by rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    have hqFace : planeDot (n i) q = h i := by
      have hri : r * h i = planeDot (n i) p := div_mul_cancel₀ _ (hh i).ne'
      change planeDot (n i) (r⁻¹ • p) = h i
      rw [planeDot_smul_right, ← hri, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    have hpq : p = r • q := by
      dsimp only [q]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    exact mem_iUnion.mpr ⟨i, r, ⟨hr.le, hr1⟩, q, ⟨hqP, hqFace⟩, hpq⟩
  · intro hp
    obtain ⟨i, r, hr, q, hq, hpq⟩ := mem_iUnion.mp hp
    refine fun k => ?_
    change planeDot (n k) p ≤ h k
    rw [hpq, planeDot_smul_right]
    exact (mul_le_mul_of_nonneg_left (hq.1 k) hr.1).trans
      (mul_le_of_le_one_left (hh k).le hr.2)

private theorem planeDot_self_zero {p : RealPlane} (he : planeDot p p = 0) : p = 0 := by
  have he' : p.1 ^ 2 + p.2 ^ 2 = 0 := by simpa only [planeDot, pow_two] using he
  have he₁ : p.1 ^ 2 = 0 := le_antisymm (by linarith only [he', sq_nonneg p.2]) (sq_nonneg _)
  have he₂ : p.2 ^ 2 = 0 := le_antisymm (by linarith only [he', sq_nonneg p.1]) (sq_nonneg _)
  exact Prod.ext (pow_eq_zero he₁) (pow_eq_zero he₂)

private theorem weighted_distinct_unit_plane_normals {u v : RealPlane} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hU : planeDot u u = 1) (hV : planeDot v v = 1)
    (huv : u ≠ v) : b • u - a • v ≠ 0 := by
  intro he
  have he' := sub_eq_zero.mp he
  have hSq : b ^ 2 = a ^ 2 := by
    calc
      b ^ 2 = planeDot (b • u) (b • u) := by
        change b ^ 2 = (b * u.1) * (b * u.1) + (b * u.2) * (b * u.2)
        have hu' : u.1 * u.1 + u.2 * u.2 = 1 := hU
        nlinarith only [congrArg (fun X : ℝ => b ^ 2 * X) hu']
      _ = planeDot (a • v) (a • v) := by rw [he']
      _ = a ^ 2 := by
        change (a * v.1) * (a * v.1) + (a * v.2) * (a * v.2) = a ^ 2
        have hv' : v.1 * v.1 + v.2 * v.2 = 1 := hV
        nlinarith only [congrArg (fun X : ℝ => a ^ 2 * X) hv']
  have hab : a = b := by
    by_contra hn
    have hprod : (b - a) * (b + a) = 0 := by nlinarith only [hSq]
    exact (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hn)) (add_pos hb ha).ne') hprod
  rw [← hab] at he'
  have h1 : a * u.1 = a * v.1 := congrArg Prod.fst he'
  have h2 : a * u.2 = a * v.2 := congrArg Prod.snd he'
  exact huv (Prod.ext (mul_left_cancel₀ ha.ne' h1) (mul_left_cancel₀ ha.ne' h2))

/-- Distinct nondegenerate directions may share an edge ray, but the
actual fans are almost everywhere disjoint. The proof works when either
face is a singleton. -/
theorem planarHalfplaneFaces_fans_aedisjoint {ι : Type*}
    (n : ι → RealPlane) (h : ι → ℝ) (hh : ∀ i, 0 < h i)
    (hUnit : ∀ i, planeDot (n i) (n i) = 1) (hn : Injective n)
    {i j : ι} (hij : i ≠ j) :
    AEDisjoint (volume : Measure RealPlane)
      (planarRadialFan (planarHalfplaneFace n h i))
      (planarRadialFan (planarHalfplaneFace n h j)) := by
  let w : RealPlane := h j • n i - h i • n j
  have hw : w ≠ 0 := weighted_distinct_unit_plane_normals (hh i) (hh j)
    (hUnit i) (hUnit j) (fun he => hij (hn he))
  let ℓ : RealPlane →ₗ[ℝ] ℝ :=
    w.1 • LinearMap.fst ℝ ℝ ℝ + w.2 • LinearMap.snd ℝ ℝ ℝ
  have hℓ (p : RealPlane) : ℓ p = planeDot w p := rfl
  have hproper : (LinearMap.ker ℓ) ≠ ⊤ := by
    intro he
    have hmem : w ∈ (LinearMap.ker ℓ) := by rw [he]; exact Submodule.mem_top
    have hz : ℓ w = 0 := LinearMap.mem_ker.mp hmem
    exact hw (planeDot_self_zero ((hℓ w).symm.trans hz))
  have hsub : planarRadialFan (planarHalfplaneFace n h i) ∩
      planarRadialFan (planarHalfplaneFace n h j) ⊆ (LinearMap.ker ℓ) := by
    intro p hp
    obtain ⟨a, ha, u, hu, hpu⟩ := hp.1
    obtain ⟨b, hb, v, hv, hpv⟩ := hp.2
    have hi : planeDot (n i) p = a * h i := by
      rw [hpu, planeDot_smul_right, hu.2]
    have hj : planeDot (n j) p = b * h j := by
      rw [hpv, planeDot_smul_right, hv.2]
    have hbij : planeDot (n i) p ≤ b * h i := by
      rw [hpv, planeDot_smul_right]
      exact mul_le_mul_of_nonneg_left (hv.1 i) hb.1
    have habi : planeDot (n j) p ≤ a * h j := by
      rw [hpu, planeDot_smul_right]
      exact mul_le_mul_of_nonneg_left (hu.1 j) ha.1
    rw [hi] at hbij
    rw [hj] at habi
    have he : a = b := le_antisymm (le_of_mul_le_mul_right hbij (hh i))
      (le_of_mul_le_mul_right habi (hh j))
    change p ∈ LinearMap.ker ℓ
    rw [LinearMap.mem_ker, hℓ]
    dsimp only [w]
    rw [planeDot_sub_smul_left, hi, hj, he]
    ring
  change (volume : Measure RealPlane)
    (planarRadialFan (planarHalfplaneFace n h i) ∩
      planarRadialFan (planarHalfplaneFace n h j)) = 0
  letI : (volume : Measure RealPlane).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  exact le_antisymm ((measure_mono hsub).trans_eq
    (Measure.addHaar_submodule volume _ hproper)) (zero_le _)

/-- Product Lebesgue area of a true finite halfplane body, from its actual
closed support segments, not an assigned signed polygon area. -/
theorem planarHalfplaneBody_area_of_actual_segments {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → RealPlane) (h : ι → ℝ) (u v : ι → RealPlane)
    (hh : ∀ i, 0 < h i) (hUnit : ∀ i, planeDot (n i) (n i) = 1) (hn : Injective n)
    (hpositive : ∀ p : RealPlane, p ≠ 0 → ∃ i, 0 < planeDot (n i) p)
    (hface : ∀ i, planarHalfplaneFace n h i = planarFaceSegment (u i) (v i)) :
    (volume : Measure RealPlane).real (planarHalfplaneBody n h) =
      ∑ i, |planeCross (u i) (v i)| / 2 := by
  classical
  let T : ι → Set RealPlane := fun i => planarRadialFan (planarHalfplaneFace n h i)
  have hT (i : ι) : T i = actualPlaneTriangle (u i) (v i) := by
    change planarRadialFan (planarHalfplaneFace n h i) = actualPlaneTriangle (u i) (v i)
    rw [hface, actualPlaneTriangle_eq_fan_segment]
  have hTC (i : ι) : IsCompact (T i) := by rw [hT]; exact actualPlaneTriangle_compact _ _
  have hNE (i : ι) : (planarHalfplaneFace n h i).Nonempty := by
    rw [hface]
    exact ⟨u i, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  rw [planarHalfplaneBody_eq_union_actual_fans n h hh hpositive hNE]
  change (volume : Measure RealPlane).real (⋃ i, T i) = _
  have hD : Set.Pairwise (↑(Finset.univ : Finset ι))
      (AEDisjoint (volume : Measure RealPlane) on T) := by
    intro i _ j _ hij
    exact planarHalfplaneFaces_fans_aedisjoint n h hh hUnit hn hij
  have hcalc := measureReal_biUnion_finset₀ hD
    (fun i _ => (hTC i).measurableSet.nullMeasurableSet)
    (fun i _ => (hTC i).measure_lt_top.ne)
  simpa only [Finset.mem_univ, iUnion_true, hT, actualPlaneTriangle_area] using hcalc

#print axioms planarHalfplaneBody_area_of_actual_segments

end EHZQuarterTurn
