import EHZActualUniformAngularTangentPolygonFaces
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace EHZQuarterTurn

def ehzMeshAxis (m : ℕ) (hm : 0 < m) (k : Fin 4) : Fin (4 * m) :=
  ⟨k.val * m, Nat.mul_lt_mul_of_pos_right k.isLt hm⟩

theorem ehzMeshAxis_angle (m : ℕ) (hm : 0 < m) (k : Fin 4) :
    ehzAngularNode m ((ehzMeshAxis m hm k).val : ℤ) = (k.val : ℝ) * (Real.pi / 2) := by
  change ((k.val * m : ℕ) : ℝ) * ehzAngularStep m = _
  rw [Nat.cast_mul, mul_assoc]
  have h := ehzAngularNode_m m hm
  simpa only [ehzAngularNode, Int.cast_natCast] using congrArg (fun a : ℝ => (k.val : ℝ) * a) h

theorem ehzMesh_four_axes (m : ℕ) (hm : 0 < m) :
    ehzMeshNormal m (ehzMeshAxis m hm 0) = (1, 0) ∧
    ehzMeshNormal m (ehzMeshAxis m hm 1) = (0, 1) ∧
    ehzMeshNormal m (ehzMeshAxis m hm 2) = (-1, 0) ∧
    ehzMeshNormal m (ehzMeshAxis m hm 3) = (0, -1) := by
  simp only [ehzMeshNormal, ehzMeshAxis_angle]
  constructor
  · norm_num [planeNormal]
  constructor
  · norm_num [planeNormal]
  constructor
  · have he : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    change planeNormal ((2 : ℝ) * (Real.pi / 2)) = (-1, 0)
    simp [he, planeNormal]
  · have he : (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
    change planeNormal (3 * (Real.pi / 2)) = (0, -1)
    simp [he, planeNormal, Real.cos_add_pi, Real.sin_add_pi]

theorem ehzMeshNormals_hit_nonzero (m : ℕ) (hm : 0 < m) :
    ∀ p : RealPlane, p ≠ 0 → ∃ i, 0 < planeDot (ehzMeshNormal m i) p := by
  intro p hp
  obtain ⟨h1, h2, h3, h4⟩ := ehzMesh_four_axes m hm
  rcases lt_trichotomy 0 p.1 with hX | hX | hX
  · exact ⟨ehzMeshAxis m hm 0, by
      simpa only [h1, planeDot, one_mul, zero_mul, add_zero] using hX⟩
  · rcases lt_trichotomy 0 p.2 with hY | hY | hY
    · exact ⟨ehzMeshAxis m hm 1, by
        simpa only [h2, planeDot, one_mul, zero_mul, zero_add] using hY⟩
    · exact (hp (Prod.ext hX.symm hY.symm)).elim
    · exact ⟨ehzMeshAxis m hm 3, by
        simpa only [h4, planeDot, neg_one_mul, zero_mul, zero_add] using neg_pos.mpr hY⟩
  · exact ⟨ehzMeshAxis m hm 2, by
      simpa only [h3, planeDot, neg_one_mul, zero_mul, add_zero] using neg_pos.mpr hX⟩

theorem ehzMeshNormal_injective (m : ℕ) (hm : 0 < m) : Function.Injective (ehzMeshNormal m) := by
  intro i j he
  let t := ehzAngularNode m (i.val : ℤ)
  let s := ehzAngularNode m (j.val : ℤ)
  have hd := ehzAngularStep_pos hm
  have hθ (k : Fin (4 * m)) : ehzAngularNode m (k.val : ℤ) ∈ Ico 0 (2 * Real.pi) := by
    have hcast : (k.val : ℝ) < (4 : ℝ) * (m : ℝ) := by exact_mod_cast k.isLt
    refine ⟨?_, ?_⟩
    · change 0 ≤ ((k.val : ℤ) : ℝ) * ehzAngularStep m
      exact mul_nonneg (by positivity) hd.le
    · rw [← ehzAngularNode_four_m m hm]
      simp only [ehzAngularNode, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat]
      exact mul_lt_mul_of_pos_right hcast hd
  have hcos : Real.cos t = Real.cos s := congrArg Prod.fst he
  have hsin : Real.sin t = Real.sin s := congrArg Prod.snd he
  have hdiff : Real.cos (t - s) = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    nlinarith only [Real.sin_sq_add_cos_sq s]
  have hts : t = s := sub_eq_zero.mp
    ((Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith only [(hθ i).1, (hθ j).2] : -(2 * Real.pi) < t - s)
      (by linarith only [(hθ j).1, (hθ i).2] : t - s < 2 * Real.pi)).mp hdiff)
  have hmul : (i.val : ℝ) * ehzAngularStep m = (j.val : ℝ) * ehzAngularStep m := by
    simpa only [t, s, ehzAngularNode, Int.cast_natCast] using hts
  have hval : (i.val : ℝ) = (j.val : ℝ) := mul_right_cancel₀ hd.ne' hmul
  apply Fin.ext
  exact_mod_cast hval

theorem actualUniformTangentPolygon_closed (K : Set RealPlane) (m : ℕ) :
    IsClosed (actualUniformTangentPolygon K m) := by
  have he : actualUniformTangentPolygon K m =
      ⋂ i : Fin (4 * m), {p | planeDot (ehzMeshNormal m i) p ≤ ehzMeshH K m i} := by
    ext p
    change (∀ i : Fin (4 * m), planeDot (ehzMeshNormal m i) p ≤ ehzMeshH K m i) ↔ _
    simp only [mem_iInter, mem_setOf_eq]
  rw [he]
  exact isClosed_iInter (fun _ => isClosed_le
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
    continuous_const)

theorem actualUniformTangentPolygon_subset_square (K : Set RealPlane) (m : ℕ) (hm : 0 < m)
    (R : ℝ) (hR : ∀ t, actualPlanarAngularSupport K t ≤ R) :
    actualUniformTangentPolygon K m ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
  intro p hp
  obtain ⟨h1, h2, h3, h4⟩ := ehzMesh_four_axes m hm
  have hB (i : Fin (4 * m)) : planeDot (ehzMeshNormal m i) p ≤ R := (hp i).trans (hR _)
  have hxP : p.1 ≤ R := by
    simpa only [h1, planeDot, one_mul, zero_mul, add_zero] using hB (ehzMeshAxis m hm 0)
  have hyP : p.2 ≤ R := by
    simpa only [h2, planeDot, one_mul, zero_mul, zero_add] using hB (ehzMeshAxis m hm 1)
  have hxM : -p.1 ≤ R := by
    simpa only [h3, planeDot, neg_one_mul, zero_mul, add_zero] using hB (ehzMeshAxis m hm 2)
  have hyM : -p.2 ≤ R := by
    simpa only [h4, planeDot, neg_one_mul, zero_mul, zero_add] using hB (ehzMeshAxis m hm 3)
  exact ⟨⟨by linarith only [hxM], hxP⟩, ⟨by linarith only [hyM], hyP⟩⟩

private theorem cyclic_sum_range_shift (k : ℕ) (f : ℕ → ℝ) (he : f k = f 0) :
    (∑ i ∈ Finset.range k, f (i + 1)) = ∑ i ∈ Finset.range k, f i := by
  have h : (∑ i ∈ Finset.range k, f (i + 1)) + f 0 =
      (∑ i ∈ Finset.range k, f i) + f k :=
    (Finset.sum_range_succ' f k).symm.trans (Finset.sum_range_succ f k)
  rw [he] at h
  linarith only [h]

/-- Exact real area of the actual tangent polygon in its full-period mesh.
The two cyclic sums are genuine sampled height squares and cell differences.
No smoothness is imposed on K. -/
theorem actualUniformTangentPolygon_real_area_mesh_formula
    (K : Set RealPlane) (hK : IsCompact K) (hne : K.Nonempty)
    (m : ℕ) (hm : 0 < m)
    (hPer : Function.Periodic (actualPlanarAngularSupport K) Real.pi)
    (hPos : ∀ t, 0 < actualPlanarAngularSupport K t) :
    let d := ehzAngularStep m
    let H := fun i : ℤ => actualPlanarAngularSupport K (ehzAngularNode m i)
    (volume : Measure RealPlane).real (actualUniformTangentPolygon K m) =
      (1 - Real.cos d) / Real.sin d * (∑ j ∈ Finset.range (4 * m), H (j : ℤ) ^ 2) -
      1 / (2 * Real.sin d) * (∑ j ∈ Finset.range (4 * m), (H ((j : ℤ) + 1) - H j) ^ 2) := by
  classical
  haveI : Nonempty (Fin (4 * m)) := ⟨ehzMeshAxis m hm 0⟩
  let d := ehzAngularStep m
  let H := fun i : ℤ => actualPlanarAngularSupport K (ehzAngularNode m i)
  let k := 4 * m
  have hs : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi
    (ehzAngularStep_pos hm) (ehzAngularStep_lt_pi hm)
  have hbasic := planarHalfplaneBody_area_of_actual_segments (ehzMeshNormal m) (ehzMeshH K m)
    (ehzMeshFaceLeft K m) (ehzMeshFaceRight K m)
    (fun i => hPos _) (fun i => plane_normal_unit _) (ehzMeshNormal_injective m hm)
    (ehzMeshNormals_hit_nonzero m hm)
    (actualUniformTangentPolygon_face_segment K hK hne m hm hPer hPos)
  let E : ℕ → ℝ := fun j =>
    H (j : ℤ) * (H ((j : ℤ) - 1) + H ((j : ℤ) + 1) -
      2 * H j * Real.cos d) / (2 * Real.sin d)
  have hTerm (i : Fin (4 * m)) :
      |planeCross (ehzMeshFaceLeft K m i) (ehzMeshFaceRight K m i)| / 2 = E i.val := by
    let j : ℕ := i.val
    let t := ehzAngularNode m (j : ℤ)
    let a := ehzFaceTangentMin K m i
    let b := ehzFaceTangentMax K m i
    have hAB : a ≤ b := ehzFaceTangent_order K hK hne m hm hPer i
    have ep : ehzAngularNode m ((j : ℤ) + 1) = t + d := by
      rw [ehzAngularNode_add]
      simp [t, d, ehzAngularNode]
    have em : ehzAngularNode m ((j : ℤ) - 1) = t - d := by
      unfold t d ehzAngularNode
      push_cast
      ring
    change |planeCross (planeTangentPoint t (H j) a)
      (planeTangentPoint t (H j) b)| / 2 = _
    rw [plane_tangentPoint_cross,
      abs_of_nonneg (mul_nonneg (hPos _).le (sub_nonneg.mpr hAB))]
    change H (j : ℤ) *
        ((actualPlanarAngularSupport K (t + d) - H j * Real.cos d) / Real.sin d -
        (H j * Real.cos d - actualPlanarAngularSupport K (t - d)) / Real.sin d) / 2 = _
    rw [← ep, ← em]
    change H (j : ℤ) *
        ((H ((j : ℤ) + 1) - H j * Real.cos d) / Real.sin d -
        (H j * Real.cos d - H ((j : ℤ) - 1)) / Real.sin d) / 2 = _
    dsimp only [E]
    field_simp [hs.ne'] <;> ring
  have hArea : (volume : Measure RealPlane).real (actualUniformTangentPolygon K m) =
      ∑ j ∈ Finset.range k,
        H (j : ℤ) * (H ((j : ℤ) - 1) + H ((j : ℤ) + 1) -
          2 * H j * Real.cos d) / (2 * Real.sin d) := by
    change _ = ∑ j ∈ Finset.range k, E j
    calc
      _ = ∑ i, |planeCross (ehzMeshFaceLeft K m i) (ehzMeshFaceRight K m i)| / 2 := hbasic
      _ = ∑ i : Fin (4 * m), E i.val := Finset.sum_congr rfl (fun i _ => hTerm i)
      _ = _ := Fin.sum_univ_eq_sum_range E (4 * m)
  have hcyc (j : ℤ) : H (j + (k : ℤ)) = H j := by
    unfold H
    rw [ehzAngularNode_add]
    have he : ehzAngularNode m (k : ℤ) = 2 * Real.pi := by
      simpa only [k, Nat.cast_mul, Nat.cast_ofNat] using ehzAngularNode_four_m m hm
    rw [he]
    have h : ehzAngularNode m j + 2 * Real.pi =
        (ehzAngularNode m j + Real.pi) + Real.pi := by ring
    rw [h, hPer, hPer]
  have h0 : H (k : ℤ) = H 0 := by simpa only [zero_add] using hcyc 0
  have hminusStep : H ((k : ℤ) - 1) = H (-1) := by
    simpa only [sub_eq_add_neg, add_comm] using hcyc (-1)
  let A := ∑ i ∈ Finset.range k, H (i : ℤ) ^ 2
  let B := ∑ i ∈ Finset.range k, H (i : ℤ) * H ((i : ℤ) + 1)
  let C := ∑ i ∈ Finset.range k, (H ((i : ℤ) + 1) - H (i : ℤ)) ^ 2
  have hPrev : (∑ i ∈ Finset.range k, H (i : ℤ) * H ((i : ℤ) - 1)) = B := by
    let f : ℕ → ℝ := fun i => H (i : ℤ) * H ((i : ℤ) - 1)
    have he : f k = f 0 := by
      dsimp only [f]
      rw [h0, hminusStep]
      norm_num
    calc
      _ = ∑ i ∈ Finset.range k, f i := rfl
      _ = ∑ i ∈ Finset.range k, f (i + 1) := (cyclic_sum_range_shift k f he).symm
      _ = B := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        ring
  have hNext : (∑ i ∈ Finset.range k, H ((i : ℤ) + 1) ^ 2) = A := by
    let f : ℕ → ℝ := fun i => H (i : ℤ) ^ 2
    have he : f k = f 0 := by dsimp [f]; rw [h0]
    simpa only [f, Nat.cast_add, Nat.cast_one] using cyclic_sum_range_shift k f he
  have hC : C = 2 * A - 2 * B := by
    calc
      C = ∑ i ∈ Finset.range k,
          (H ((i : ℤ) + 1) ^ 2 + H (i : ℤ) ^ 2 - 2 * (H (i : ℤ) * H ((i : ℤ) + 1))) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hNext]
        change A + A - 2 * B = 2 * A - 2 * B
        ring
  have hnum : (∑ j ∈ Finset.range k,
      H (j : ℤ) * (H ((j : ℤ) - 1) + H ((j : ℤ) + 1) -
        2 * H j * Real.cos d)) = 2 * B - 2 * Real.cos d * A := by
    calc
      _ = ∑ j ∈ Finset.range k, (H (j : ℤ) * H ((j : ℤ) - 1) +
          H j * H ((j : ℤ) + 1) - (2 * Real.cos d) * H j ^ 2) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hPrev]
        change B + B - 2 * Real.cos d * A = _
        ring
  change _ = (1 - Real.cos d) / Real.sin d * A - 1 / (2 * Real.sin d) * C
  rw [hArea, ← Finset.sum_div, hnum, hC]
  field_simp [hs.ne'] <;> ring

#print axioms actualUniformTangentPolygon_real_area_mesh_formula

end EHZQuarterTurn
