import SylvesterTriangleGeometry

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace SylvesterTriangle
set_option maxHeartbeats 1000000

def wedgeClosed (u b a z : ℝ) : Set Plane :=
  {p | p.2 ∈ Icc 0 z ∧ p.1 ∈ Icc (u+b*p.2) (u+a*p.2)}

theorem wedgeClosed_convex (u b a z : ℝ) : Convex ℝ (wedgeClosed u b a z) := by
  rintro p hp q hq d e hd he hde
  have h₁ : d*p.2+e*q.2 ∈ Icc 0 z := convex_Icc _ _ hp.1 hq.1 hd he hde
  have hpL := mul_le_mul_of_nonneg_left (show u+b*p.2≤p.1 from hp.2.1) hd
  have hpR := mul_le_mul_of_nonneg_left (show p.1≤u+a*p.2 from hp.2.2) hd
  have hqL := mul_le_mul_of_nonneg_left (show u+b*q.2≤q.1 from hq.2.1) he
  have hqR := mul_le_mul_of_nonneg_left (show q.1≤u+a*q.2 from hq.2.2) he
  exact ⟨h₁,by change (u+b*(d*p.2+e*q.2)≤d*p.1+e*q.1) ∧
    d*p.1+e*q.1≤u+a*(d*p.2+e*q.2); constructor <;> nlinarith [congrArg (fun x : ℝ => x*u) hde]⟩

theorem wedgeClosed_hull (u b a z : ℝ) (hba : b < a) (hz : 0 < z) :
    wedgeClosed u b a z = convexHull ℝ ({(u,0),(u+b*z,z),(u+a*z,z)} : Set Plane) := by
  have hh : u+b*z ≤ u+a*z := by nlinarith
  refine Subset.antisymm (fun p hp => ?_) (convexHull_min ?_ (wedgeClosed_convex _ _ _ _))
  · let L := p.2/z
    let R := (p.1-u-b*p.2)/((a-b)*z)
    have hp0 : 0 ≤ p.2 := hp.1.1
    have hpz : p.2 ≤ z := hp.1.2
    have hL : L*z=p.2 := div_mul_cancel₀ _ hz.ne'
    have hden : 0 < (a-b)*z := mul_pos (sub_pos.mpr hba) hz
    have hR : R*((a-b)*z)=p.1-u-b*p.2 := div_mul_cancel₀ _ hden.ne'
    have hpos : 0 ≤ R := div_nonneg (by have h := hp.2.1; change u+b*p.2≤p.1 at h; linarith) hden.le
    have hl : 0 ≤ 1-L := sub_nonneg.mpr ((div_le_one hz).mpr hpz)
    have hr : 0 ≤ L-R := by
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hden).mpr
      have h := hp.2.2
      change p.1≤u+a*p.2 at h
      calc
        p.1-u-b*p.2 ≤ (a-b)*p.2 := by linarith
        _ = L*((a-b)*z) := by rw [← hL]; ring
    let w : Fin 3 → ℝ := ![1-L,L-R,R]
    let v : Fin 3 → Plane := ![(u,0),(u+b*z,z),(u+a*z,z)]
    refine mem_convexHull_of_exists_fintype w v (fun j => ?_) ?_ (fun j => ?_) ?_
    · fin_cases j <;> first | exact hl | exact hr | exact hpos
    · simp [w,Fin.sum_univ_succ]
    · fin_cases j <;> simp [v]
    · apply Prod.ext <;> simp [w,v,Fin.sum_univ_succ] <;>
        nlinarith [congrArg (fun t : ℝ => b*t) hL]
  · intro p hp
    rcases (show p=(u,0) ∨ p=(u+b*z,z) ∨ p=(u+a*z,z) by
      simpa only [mem_insert_iff,mem_singleton_iff] using hp) with rfl|rfl|rfl
    · simp [wedgeClosed,hz.le]
    · exact ⟨⟨hz.le,le_rfl⟩,le_rfl,hh⟩
    · exact ⟨⟨hz.le,le_rfl⟩,hh,le_rfl⟩

namespace NormalBody

theorem left_closed_triangle (K : NormalBody) {a z x : ℝ} (hz : 0 < z) (hzH : z < K.height)
    (ht : K.carrier = convexHull ℝ ({(0,0),(1,0),(x,K.height)} : Set Plane))
    (hp : a*z ∈ Ioo (K.left z) (K.right z)) :
    closedSubbody K a z (-1) 0 = convexHull ℝ ({(0,0),(K.left z,z),(a*z,z)} : Set Plane) := by
  let b := x/K.height
  have hb (p : ℝ) (hp : p ∈ Icc 0 K.height) : K.left p = b*p :=
    (K.triangle_slices ht hp).1
  have hbz := hb z ⟨hz.le,hzH.le⟩
  have hba : b < a := (mul_lt_mul_iff_left₀ hz).mp (hbz ▸ hp.1)
  rw [hbz, ← show wedgeClosed 0 b a z = convexHull ℝ ({(0,0),(b*z,z),(a*z,z)} : Set Plane) from by simpa only [zero_add] using wedgeClosed_hull 0 b a z hba hz]
  ext p
  have hS : p ∈ K.carrier ↔ p.1 ∈ K.slice p.2 := by cases p; rfl
  constructor
  · intro h
    have hyp : p.2 ∈ Icc 0 z := ⟨(K.heightBounds h.1.1).1,h.1.2⟩
    have hpC := hS.mp h.1.1
    rw [(K.endpoints ⟨hyp.1,hyp.2.trans hzH.le⟩).2.2,hb _ ⟨hyp.1,hyp.2.trans hzH.le⟩] at hpC
    exact ⟨hyp,by simpa using hpC.1,by have h₁ : 0 ≤ (-1)*(p.1-0-a*p.2) := h.2; change p.1 ≤ 0+a*p.2; linarith⟩
  · intro h
    have hw : p.2 ∈ Icc 0 K.height := ⟨h.1.1,h.1.2.trans hzH.le⟩
    have hP : p.1 ∈ K.slice p.2 := by
      rw [(K.endpoints hw).2.2,hb _ hw,(K.triangle_slices ht hw).2]
      have hw' := (K.triangle_slices ht ⟨hz.le,hzH.le⟩).2
      have hu := hp.2
      rw [hw'] at hu
      have he : 1+(b-1/K.height)*z = 1+(x/K.height-1/K.height)*z := rfl
      change a*z < 1+(b-1/K.height)*z at hu
      have hu' : (a-b+1/K.height)*z ≤ 1 := by linarith
      have hineq : (a-b+1/K.height)*p.2 ≤ 1 := by
        exact (mul_le_mul_of_nonneg_left h.1.2 (add_nonneg (sub_nonneg.mpr hba.le) (div_nonneg zero_le_one K.height_pos.le))).trans hu'
      exact ⟨by have h₁ := h.2.1; simpa using h₁,by
        have h₂ : p.1≤0+a*p.2 := h.2.2
        change p.1 ≤ 1+(b-1/K.height)*p.2
        nlinarith⟩
    exact ⟨⟨hS.mpr hP,h.1.2⟩,by have h₂ : p.1≤0+a*p.2 := h.2.2; change 0 ≤ (-1)*(p.1-0-a*p.2); linarith⟩

theorem right_closed_triangle (K : NormalBody) {a z x : ℝ} (hz : 0 < z) (hzH : z < K.height)
    (ht : K.carrier = convexHull ℝ ({(0,0),(1,0),(x,K.height)} : Set Plane))
    (hp : a*z ∈ Ioo (K.left z) (K.right z)) :
    closedSubbody K (a-1/z) z 1 1 = convexHull ℝ ({(1,0),(a*z,z),(K.right z,z)} : Set Plane) := by
  let b := x/K.height-1/K.height
  have hb (p : ℝ) (hp : p ∈ Icc 0 K.height) : K.right p = 1+b*p :=
    (K.triangle_slices ht hp).2
  have hbz := hb z ⟨hz.le,hzH.le⟩
  have vz : (1/z)*z=1 := by field_simp
  have ha : 1+(a-1/z)*z=a*z := by nlinarith
  have hba : a-1/z < b := by
    apply (mul_lt_mul_iff_right₀ hz).mp
    have hh := hp.2
    rw [hbz] at hh
    linarith
  rw [hbz,← ha, ← wedgeClosed_hull 1 (a-1/z) b z hba hz]
  ext p
  have hS : p ∈ K.carrier ↔ p.1 ∈ K.slice p.2 := by cases p; rfl
  constructor
  · intro h
    have hyp : p.2 ∈ Icc 0 z := ⟨(K.heightBounds h.1.1).1,h.1.2⟩
    have hpC := hS.mp h.1.1
    rw [(K.endpoints ⟨hyp.1,hyp.2.trans hzH.le⟩).2.2,hb _ ⟨hyp.1,hyp.2.trans hzH.le⟩] at hpC
    exact ⟨hyp,by have h₁ : 0 ≤ 1*(p.1-1-(a-1/z)*p.2) := h.2; linarith,hpC.2⟩
  · intro h
    have hw : p.2 ∈ Icc 0 K.height := ⟨h.1.1,h.1.2.trans hzH.le⟩
    have hP : p.1 ∈ K.slice p.2 := by
      rw [(K.endpoints hw).2.2,(K.triangle_slices ht hw).1,hb _ hw]
      have hu := hp.1
      rw [(K.triangle_slices ht ⟨hz.le,hzH.le⟩).1] at hu
      have hu' : (x/K.height-(a-1/z))*z ≤ 1 := by linarith
      have hineq : (x/K.height-(a-1/z))*p.2 ≤ 1 := by
        by_cases hs : 0 ≤ x/K.height-(a-1/z)
        · exact (mul_le_mul_of_nonneg_left h.1.2 hs).trans hu'
        · have h := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) h.1.1
          linarith
      exact ⟨by have h₁ : 1+(a-1/z)*p.2≤p.1 := h.2.1; nlinarith,h.2.2⟩
    exact ⟨⟨hS.mpr hP,h.1.2⟩,by have h₁ : 1+(a-1/z)*p.2≤p.1 := h.2.1; change 0 ≤ 1*(p.1-1-(a-1/z)*p.2); linarith⟩

end NormalBody
end SylvesterTriangle
