import EHZActualTangentAngularFaceMonotonicity
import EHZPlanarSantaloActualSupportData
import Mathlib.Algebra.Field.Periodic
import Mathlib.Tactic

noncomputable section
open Set
open scoped BigOperators
namespace EHZQuarterTurn

def ehzAngularStep (m : ℕ) : ℝ := Real.pi / (2 * (m : ℝ))
def ehzAngularNode (m : ℕ) (i : ℤ) : ℝ := (i : ℝ) * ehzAngularStep m
def ehzMeshNormal (m : ℕ) (i : Fin (4 * m)) : RealPlane :=
  planeNormal (ehzAngularNode m (i.val : ℤ))
def ehzMeshH (K : Set RealPlane) (m : ℕ) (i : Fin (4 * m)) : ℝ :=
  actualPlanarAngularSupport K (ehzAngularNode m (i.val : ℤ))

def actualUniformTangentPolygon (K : Set RealPlane) (m : ℕ) : Set RealPlane :=
  planarHalfplaneBody (ehzMeshNormal m) (ehzMeshH K m)

theorem ehzAngularStep_pos {m : ℕ} (hm : 0 < m) : 0 < ehzAngularStep m := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  exact div_pos Real.pi_pos (mul_pos (by norm_num) hmr)

theorem ehzAngularStep_lt_pi {m : ℕ} (hm : 0 < m) : ehzAngularStep m < Real.pi := by
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hm)
  have hmp : (0 : ℝ) < m := zero_lt_one.trans_le hmr
  unfold ehzAngularStep
  rw [div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hmp)]
  calc
    Real.pi = Real.pi * 1 := by ring
    _ < _ := mul_lt_mul_of_pos_left (by linarith only [hmr]) Real.pi_pos

theorem ehzAngularNode_add (m : ℕ) (i j : ℤ) :
    ehzAngularNode m (i + j) = ehzAngularNode m i + ehzAngularNode m j := by
  unfold ehzAngularNode
  rw [Int.cast_add, add_mul]

theorem ehzAngularNode_m (m : ℕ) (hm : 0 < m) :
    ehzAngularNode m (m : ℤ) = Real.pi / 2 := by
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [ehzAngularNode, ehzAngularStep, Int.cast_natCast]
  field_simp [hmr] <;> ring

theorem ehzAngularNode_two_m (m : ℕ) (hm : 0 < m) :
    ehzAngularNode m (2 * (m : ℤ)) = Real.pi := by
  have h := ehzAngularNode_m m hm
  unfold ehzAngularNode at h ⊢
  push_cast at h ⊢
  linarith only [h]

theorem ehzAngularNode_four_m (m : ℕ) (hm : 0 < m) :
    ehzAngularNode m (4 * (m : ℤ)) = 2 * Real.pi := by
  have h := ehzAngularNode_m m hm
  unfold ehzAngularNode at h ⊢
  push_cast at h ⊢
  linarith only [h]

theorem ehzMeshPeriodic_reduce_integer {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (m : ℕ) (hm : 0 < m) (j : ℤ) :
    f (ehzAngularNode m j) = f (ehzAngularNode m (j % (4 * (m : ℤ)))) := by
  let P : ℤ := 4 * (m : ℤ)
  let u : ℤ := j % P
  let v : ℤ := j / P
  have hj : u + P * v = j := Int.emod_add_ediv j P
  have hp : ehzAngularNode m P = 2 * Real.pi := ehzAngularNode_four_m m hm
  have hv : ehzAngularNode m (P * v) = v • (2 * Real.pi) := by
    change ((P * v : ℤ) : ℝ) * ehzAngularStep m = _
    rw [Int.cast_mul, zsmul_eq_mul]
    change ((P : ℝ) * (v : ℝ)) * ehzAngularStep m = _
    rw [mul_comm (P : ℝ), mul_assoc]
    change (v : ℝ) * ehzAngularNode m P = _
    rw [hp]
  change f (ehzAngularNode m j) = f (ehzAngularNode m u)
  rw [← hj, ehzAngularNode_add, hv]
  exact (hf.zsmul v) _

private theorem angularDot_periodic_two_pi (p : RealPlane) :
    Function.Periodic (fun t => angularDot t p) (2 * Real.pi) := by
  intro t
  change p.1 * Real.cos (t + 2 * Real.pi) + p.2 * Real.sin (t + 2 * Real.pi) = p.1 * Real.cos t + p.2 * Real.sin t
  rw [Real.cos_periodic t, Real.sin_periodic t]

private theorem angularDot_periodic_shift (p : RealPlane) (t : ℝ) :
    Function.Periodic (fun a => angularDot (t + a) p) (2 * Real.pi) := by
  intro a
  change angularDot (t + (a + 2 * Real.pi)) p = angularDot (t + a) p
  rw [← add_assoc]
  exact angularDot_periodic_two_pi p (t + a)

private theorem actual_angular_support_period_two (K : Set RealPlane)
    (h : Function.Periodic (actualPlanarAngularSupport K) Real.pi) :
    Function.Periodic (actualPlanarAngularSupport K) (2 * Real.pi) := by
  intro t
  rw [show t + 2 * Real.pi = (t + Real.pi) + Real.pi by ring, h, h]

private theorem actual_angular_support_period_shift (K : Set RealPlane)
    (h : Function.Periodic (actualPlanarAngularSupport K) (2 * Real.pi)) (t : ℝ) :
    Function.Periodic (fun a => actualPlanarAngularSupport K (t + a)) (2 * Real.pi) := by
  intro a
  change actualPlanarAngularSupport K (t + (a + 2 * Real.pi)) = actualPlanarAngularSupport K (t + a)
  rw [← add_assoc]
  exact h (t + a)

theorem actualUniformTangentPolygon_mem_integer_iff (K : Set RealPlane) {m : ℕ} (hm : 0 < m)
    (hPer : Function.Periodic (actualPlanarAngularSupport K) Real.pi) (p : RealPlane) :
    p ∈ actualUniformTangentPolygon K m ↔
      ∀ j : ℤ, angularDot (ehzAngularNode m j) p ≤
        actualPlanarAngularSupport K (ehzAngularNode m j) := by
  constructor
  · intro hp j
    let P : ℤ := 4 * (m : ℤ)
    let u : ℤ := j % P
    have hP : 0 < P := by
      dsimp [P]
      exact mul_pos (by decide) (by exact_mod_cast hm)
    have hu0 : 0 ≤ u := Int.emod_nonneg _ hP.ne'
    have huP : u < P := Int.emod_lt_of_pos _ hP
    have hu : ((u.toNat : ℕ) : ℤ) = u := Int.toNat_of_nonneg hu0
    have huN : u.toNat < 4 * m := by
      have h : (u.toNat : ℤ) < ((4 * m : ℕ) : ℤ) := by simpa only [hu, Nat.cast_mul, Nat.cast_ofNat] using huP
      exact_mod_cast h
    let i : Fin (4 * m) := ⟨u.toNat, huN⟩
    have hpi := hp i
    change planeDot (planeNormal (ehzAngularNode m (u.toNat : ℤ))) p ≤
      actualPlanarAngularSupport K (ehzAngularNode m (u.toNat : ℤ)) at hpi
    rw [plane_normal_dot_eq_angularDot, hu] at hpi
    rw [ehzMeshPeriodic_reduce_integer (angularDot_periodic_two_pi p) m hm j,
      ehzMeshPeriodic_reduce_integer (actual_angular_support_period_two K hPer) m hm j]
    exact hpi
  · intro hp i
    change planeDot (planeNormal (ehzAngularNode m (i.val : ℤ))) p ≤ _
    rw [plane_normal_dot_eq_angularDot]
    exact hp (i.val : ℤ)

theorem subset_actualUniformTangentPolygon (K : Set RealPlane) (hK : IsCompact K)
    (hne : K.Nonempty) (m : ℕ) : K ⊆ actualUniformTangentPolygon K m := by
  intro p hp i
  change planeDot (planeNormal (ehzAngularNode m (i.val : ℤ))) p ≤ _
  rw [plane_normal_dot_eq_angularDot]
  exact (angularSupport_isGreatest K hK hne _).2 ⟨p, hp, rfl⟩

def ehzFaceTangentMin (K : Set RealPlane) (m : ℕ) (i : Fin (4 * m)) : ℝ :=
  let t := ehzAngularNode m (i.val : ℤ)
  let d := ehzAngularStep m
  (actualPlanarAngularSupport K t * Real.cos d - actualPlanarAngularSupport K (t - d)) /
    Real.sin d

def ehzFaceTangentMax (K : Set RealPlane) (m : ℕ) (i : Fin (4 * m)) : ℝ :=
  let t := ehzAngularNode m (i.val : ℤ)
  let d := ehzAngularStep m
  (actualPlanarAngularSupport K (t + d) - actualPlanarAngularSupport K t * Real.cos d) /
    Real.sin d

def ehzMeshFaceLeft (K : Set RealPlane) (m : ℕ) (i : Fin (4 * m)) : RealPlane :=
  planeTangentPoint (ehzAngularNode m (i.val : ℤ)) (ehzMeshH K m i)
    (ehzFaceTangentMin K m i)
def ehzMeshFaceRight (K : Set RealPlane) (m : ℕ) (i : Fin (4 * m)) : RealPlane :=
  planeTangentPoint (ehzAngularNode m (i.val : ℤ)) (ehzMeshH K m i)
    (ehzFaceTangentMax K m i)

private theorem tangentPoint_neighbor_conditions (K : Set RealPlane)
    (m : ℕ) (hm : 0 < m) (i : Fin (4 * m)) (s : ℝ) :
    let t := ehzAngularNode m (i.val : ℤ)
    let d := ehzAngularStep m
    let w := planeTangentPoint t (ehzMeshH K m i) s
    (angularDot (t - d) w ≤ actualPlanarAngularSupport K (t - d) ∧
      angularDot (t + d) w ≤ actualPlanarAngularSupport K (t + d)) ↔
      s ∈ Icc (ehzFaceTangentMin K m i) (ehzFaceTangentMax K m i) := by
  let t := ehzAngularNode m (i.val : ℤ)
  let d := ehzAngularStep m
  let H := actualPlanarAngularSupport K t
  let w := planeTangentPoint t H s
  have hs : 0 < Real.sin d :=
    Real.sin_pos_of_pos_of_lt_pi (ehzAngularStep_pos hm) (ehzAngularStep_lt_pi hm)
  have ha := plane_tangentPoint_coordinates t H s
  have hplus : angularDot (t + d) w = H * Real.cos d + s * Real.sin d := by
    rw [plane_angularDot_add, ha.1, ha.2]
  have hminus : angularDot (t - d) w = H * Real.cos d - s * Real.sin d := by
    rw [sub_eq_add_neg, plane_angularDot_add, ha.1, ha.2, Real.cos_neg, Real.sin_neg]
    ring
  change (angularDot (t - d) w ≤ _ ∧ angularDot (t + d) w ≤ _) ↔ _
  rw [hminus, hplus]
  change _ ↔
    (H * Real.cos d - actualPlanarAngularSupport K (t - d)) / Real.sin d ≤ s ∧
      s ≤ (actualPlanarAngularSupport K (t + d) - H * Real.cos d) / Real.sin d
  rw [div_le_iff₀ hs, le_div_iff₀ hs]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]

private theorem mesh_neighbor_conditions_on_body (K : Set RealPlane)
    (m : ℕ) (hm : 0 < m) (hPer : Function.Periodic (actualPlanarAngularSupport K) Real.pi)
    (i : Fin (4 * m)) (s : ℝ)
    (hp : planeTangentPoint (ehzAngularNode m (i.val : ℤ)) (ehzMeshH K m i) s ∈
      actualUniformTangentPolygon K m) :
    s ∈ Icc (ehzFaceTangentMin K m i) (ehzFaceTangentMax K m i) := by
  let w := planeTangentPoint (ehzAngularNode m (i.val : ℤ)) (ehzMeshH K m i) s
  have hall := (actualUniformTangentPolygon_mem_integer_iff K hm hPer w).mp hp
  apply (tangentPoint_neighbor_conditions K m hm i s).mp
  constructor
  · have e : ehzAngularNode m ((i.val : ℤ) - 1) =
        ehzAngularNode m (i.val : ℤ) - ehzAngularStep m := by
      unfold ehzAngularNode
      push_cast
      ring
    simpa only [e] using hall ((i.val : ℤ) - 1)
  · have e : ehzAngularNode m ((i.val : ℤ) + 1) =
        ehzAngularNode m (i.val : ℤ) + ehzAngularStep m := by
      unfold ehzAngularNode
      push_cast
      ring
    simpa only [e] using hall ((i.val : ℤ) + 1)

private theorem tangentPoint_in_body_of_neighbor_conditions
    (K : Set RealPlane) (hK : IsCompact K) (hne : K.Nonempty) (m : ℕ) (hm : 0 < m)
    (hPer : Function.Periodic (actualPlanarAngularSupport K) Real.pi)
    (hPos : ∀ t, 0 < actualPlanarAngularSupport K t)
    (i : Fin (4 * m)) (s : ℝ)
    (hs : s ∈ Icc (ehzFaceTangentMin K m i) (ehzFaceTangentMax K m i)) :
    planeTangentPoint (ehzAngularNode m (i.val : ℤ)) (ehzMeshH K m i) s ∈
      actualUniformTangentPolygon K m := by
  let t := ehzAngularNode m (i.val : ℤ)
  let d := ehzAngularStep m
  let h := actualPlanarAngularSupport K
  let w := planeTangentPoint t (h t) s
  let P : ℤ := 4 * (m : ℤ)
  let N : ℤ := 2 * (m : ℤ)
  have hP : 0 < P := by
    dsimp [P]
    exact mul_pos (by decide) (by exact_mod_cast hm)
  have hNangle : ehzAngularNode m N = Real.pi := ehzAngularNode_two_m m hm
  have hPangle : ehzAngularNode m P = 2 * Real.pi := ehzAngularNode_four_m m hm
  have hd : 0 < d := ehzAngularStep_pos hm
  have hTwo := actual_angular_support_period_two K hPer
  obtain ⟨hnearM, hnearP⟩ := (tangentPoint_neighbor_conditions K m hm i s).mpr hs
  refine (actualUniformTangentPolygon_mem_integer_iff K hm hPer w).mpr (fun j => ?_)
  let r : ℤ := (j - (i.val : ℤ)) % P
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hP.ne'
  have hrP : r < P := Int.emod_lt_of_pos _ hP
  have hangle : ehzAngularNode m j = t + ehzAngularNode m (j - (i.val : ℤ)) := by
    rw [← ehzAngularNode_add]
    have he : (i.val : ℤ) + (j - (i.val : ℤ)) = j := by omega
    rw [he]
  rw [hangle]
  have hmodDot := ehzMeshPeriodic_reduce_integer (angularDot_periodic_shift w t)
    m hm (j - (i.val : ℤ))
  have hmodH := ehzMeshPeriodic_reduce_integer (actual_angular_support_period_shift K hTwo t)
    m hm (j - (i.val : ℤ))
  change angularDot (t + ehzAngularNode m (j - (i.val : ℤ))) w =
    angularDot (t + ehzAngularNode m r) w at hmodDot
  change h (t + ehzAngularNode m (j - (i.val : ℤ))) =
    h (t + ehzAngularNode m r) at hmodH
  change angularDot (t + ehzAngularNode m (j - (i.val : ℤ))) w ≤ h (t + ehzAngularNode m (j - (i.val : ℤ)))
  rw [hmodDot, hmodH]
  rcases eq_or_lt_of_le hr0 with hrz | hrpos
  · have hrz' : r = 0 := hrz.symm
    have e : ehzAngularNode m r = 0 := by simp [ehzAngularNode, hrz']
    rw [e, add_zero, (plane_tangentPoint_coordinates t (h t) s).1]
  rcases lt_trichotomy r N with hlt | heq | hgt
  · have hb0 : (1 : ℤ) ≤ r := by omega
    have hb1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hb0
    have hαd : d ≤ ehzAngularNode m r := by
      change d ≤ (r : ℝ) * d
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb1 hd.le
    have hαπ : ehzAngularNode m r < Real.pi := by
      rw [← hNangle]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hd
    simpa only [one_mul] using nearest_tangent_constraint_dominates_same_semicircle
      K hK hne t d (ehzAngularNode m r) 1 s hd hαd hαπ (Or.inl rfl)
      (by simpa only [one_mul] using hnearP)
  · rw [heq, hNangle, plane_angularDot_add, Real.cos_pi, Real.sin_pi, mul_zero, add_zero,
      (plane_tangentPoint_coordinates t (h t) s).1, mul_neg_one]
    have hpt : h (t + Real.pi) = h t := hPer t
    rw [hpt]
    linarith only [hPos t]
  · let u : ℤ := P - r
    have hu1 : 1 ≤ u := by dsimp [u]; omega
    have huN : u < N := by dsimp [u, P, N] at *; omega
    have hαd : d ≤ ehzAngularNode m u := by
      change d ≤ (u : ℝ) * d
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ (u : ℝ) by exact_mod_cast hu1) hd.le
    have hαπ : ehzAngularNode m u < Real.pi := by
      rw [← hNangle]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast huN) hd
    have hback : t + ehzAngularNode m r =
        (t + -1 * ehzAngularNode m u) + 2 * Real.pi := by
      rw [← hPangle]
      unfold ehzAngularNode
      dsimp [u]
      push_cast
      ring
    have hdper : angularDot ((t + -1 * ehzAngularNode m u) + 2 * Real.pi) w = angularDot (t + -1 * ehzAngularNode m u) w := angularDot_periodic_two_pi w _
    have hhper : h ((t + -1 * ehzAngularNode m u) + 2 * Real.pi) = h (t + -1 * ehzAngularNode m u) := hTwo _
    rw [hback, hdper, hhper]
    exact nearest_tangent_constraint_dominates_same_semicircle
      K hK hne t d (ehzAngularNode m u) (-1) s hd hαd hαπ (Or.inr rfl)
      (by simpa only [neg_one_mul, sub_eq_add_neg] using hnearM)

theorem ehzFaceTangent_order (K : Set RealPlane) (hK : IsCompact K)
    (hne : K.Nonempty) (m : ℕ) (hm : 0 < m)
    (hPer : Function.Periodic (actualPlanarAngularSupport K) Real.pi) (i : Fin (4 * m)) :
    ehzFaceTangentMin K m i ≤ ehzFaceTangentMax K m i := by
  let t := ehzAngularNode m (i.val : ℤ)
  obtain ⟨p, hpK, hpmax⟩ := (angularSupport_isGreatest K hK hne t).1
  let s := planeTangentCoordinate t p
  have hw : planeTangentPoint t (ehzMeshH K m i) s = p := by
    change planeTangentPoint t (actualPlanarAngularSupport K t) s = p
    rw [← hpmax]
    exact plane_tangentPoint_recovers t p
  have hwP : planeTangentPoint t (ehzMeshH K m i) s ∈ actualUniformTangentPolygon K m := by
    rw [hw]
    exact subset_actualUniformTangentPolygon K hK hne m hpK
  have hb := mesh_neighbor_conditions_on_body K m hm hPer i s hwP
  exact hb.1.trans hb.2

/-- The actual angular face is exactly the segment delimited by its
two immediate sampled neighbors. The body itself is the finite exact
intersection, not a formal polygon associated just to sampled values. -/
theorem actualUniformTangentPolygon_face_segment (K : Set RealPlane) (hK : IsCompact K)
    (hne : K.Nonempty) (m : ℕ) (hm : 0 < m)
    (hPer : Function.Periodic (actualPlanarAngularSupport K) Real.pi)
    (hPos : ∀ t, 0 < actualPlanarAngularSupport K t) (i : Fin (4 * m)) :
    planarHalfplaneFace (ehzMeshNormal m) (ehzMeshH K m) i =
      planarFaceSegment (ehzMeshFaceLeft K m i) (ehzMeshFaceRight K m i) := by
  let t := ehzAngularNode m (i.val : ℤ)
  let H := ehzMeshH K m i
  let a := ehzFaceTangentMin K m i
  let b := ehzFaceTangentMax K m i
  have hab : a ≤ b := ehzFaceTangent_order K hK hne m hm hPer i
  ext p
  constructor
  · intro hp
    let s := planeTangentCoordinate t p
    have he : angularDot t p = H := (plane_normal_dot_eq_angularDot t p).symm.trans hp.2
    have hw : planeTangentPoint t H s = p := by
      rw [← he]
      exact plane_tangentPoint_recovers t p
    have hwP : planeTangentPoint t H s ∈ actualUniformTangentPolygon K m := by
      rw [hw]
      exact hp.1
    have hsm := mesh_neighbor_conditions_on_body K m hm hPer i s hwP
    have hseg := (planeTangentPoint_affineSegment t H s a b hab).mpr hsm
    simpa only [hw] using hseg
  · intro hp
    have hmid : angularDot t p = H := by
      obtain ⟨r, _, hr⟩ := hp
      change p = (1 - r) • planeTangentPoint t H a + r • planeTangentPoint t H b at hr
      rw [hr]
      have h1 := (plane_tangentPoint_coordinates t H a).1
      have h2 := (plane_tangentPoint_coordinates t H b).1
      change angularDot t ((1 - r) • planeTangentPoint t H a + r • planeTangentPoint t H b) = H
      let x := planeTangentPoint t H a
      let y := planeTangentPoint t H b
      change angularDot t ((1 - r) • x + r • y) = _
      have he : angularDot t ((1 - r) • x + r • y) =
          (1 - r) * angularDot t x + r * angularDot t y := by
        change ((1 - r) * x.1 + r * y.1) * Real.cos t +
          ((1 - r) * x.2 + r * y.2) * Real.sin t = _
        unfold angularDot
        ring
      rw [he, h1, h2]
      ring
    let s := planeTangentCoordinate t p
    have hw : planeTangentPoint t H s = p := by
      rw [← hmid]
      exact plane_tangentPoint_recovers t p
    have hs := (planeTangentPoint_affineSegment t H s a b hab).mp
      (by simpa only [hw] using hp)
    have hP := tangentPoint_in_body_of_neighbor_conditions K hK hne m hm hPer hPos i s hs
    rw [show planeTangentPoint (ehzAngularNode m (i.val : ℤ)) (ehzMeshH K m i) s = p from hw] at hP
    exact ⟨hP, (plane_normal_dot_eq_angularDot t p).trans hmid⟩

#print axioms actualUniformTangentPolygon_face_segment

end EHZQuarterTurn
