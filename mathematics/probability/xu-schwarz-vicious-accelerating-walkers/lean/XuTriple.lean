import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace XuSchwarz

def ascendingTriples (N : ℕ) : Finset (Fin N × Fin N × Fin N) :=
  Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2

noncomputable def signedTripleSum (N : ℕ) (x v : Fin N → ℝ) (g : ℝ → ℝ → ℝ) : ℝ :=
  ∑ t ∈ ascendingTriples N,
    let a := g (x t.2.1 - x t.1) (v t.2.1 - v t.1)
    let b := g (x t.2.2 - x t.2.1) (v t.2.2 - v t.2.1)
    let c := g (x t.2.2 - x t.1) (v t.2.2 - v t.1)
    a*c - a*b + c*b

theorem term_factor (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a*c-a*b+c*b = a*c*b*(a⁻¹+b⁻¹-c⁻¹) := by
  field_simp [ha.ne', hb.ne', hc.ne']
  ; ring

theorem signedTripleSum_pos {N : ℕ} (hN : 3 ≤ N) (x v : Fin N → ℝ)
    (hx : StrictMono x) (g : ℝ → ℝ → ℝ)
    (hg : ∀ a > 0, ∀ u, 0 < g a u)
    (hs : ∀ a b, 0 < a → 0 < b → ∀ u w,
      (g (a+b) (u+w))⁻¹ < (g a u)⁻¹ + (g b w)⁻¹) :
    0 < signedTripleSum N x v g := by
  unfold signedTripleSum
  apply Finset.sum_pos
  · rintro ⟨i,j,k⟩ ht
    have hij : i < j := (Finset.mem_filter.mp ht).2.1
    have hjk : j < k := (Finset.mem_filter.mp ht).2.2
    dsimp only
    have ha := hg (x j - x i) (sub_pos.mpr (hx hij)) (v j-v i)
    have hb := hg (x k - x j) (sub_pos.mpr (hx hjk)) (v k-v j)
    have hc := hg (x k - x i) (sub_pos.mpr (hx (hij.trans hjk))) (v k-v i)
    have h := hs (x j-x i) (x k-x j) (sub_pos.mpr (hx hij)) (sub_pos.mpr (hx hjk))
      (v j-v i) (v k-v j)
    have ex : (x j-x i)+(x k-x j)=x k-x i := by ring
    have ev : (v j-v i)+(v k-v j)=v k-v i := by ring
    rw [ex,ev] at h
    rw [term_factor _ _ _ ha hb hc]
    exact mul_pos (mul_pos (mul_pos ha hc) hb) (sub_pos.mpr h)
  · refine ⟨(⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩), ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (0 : ℕ) < 1 ∧ (1 : ℕ) < 2
    omega

theorem signedTripleSum_two (x v : Fin 2 → ℝ) (g : ℝ → ℝ → ℝ) :
    signedTripleSum 2 x v g = 0 := by
  have h : ascendingTriples 2 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨i,j,k⟩ ht
    have hij : i < j := (Finset.mem_filter.mp ht).2.1
    have hjk : j < k := (Finset.mem_filter.mp ht).2.2
    omega
  simp [signedTripleSum, h]

end XuSchwarz
#print axioms XuSchwarz.signedTripleSum_pos
#print axioms XuSchwarz.signedTripleSum_two

namespace XuSchwarz
/-- Midpoint convexity, degree-one homogeneity, and strict radius monotonicity
    imply strict subadditivity after the radius substitution. -/
theorem perspective_strict_subadd
    (P : ℝ → ℝ → ℝ) (radius : ℝ → ℝ)
    (hp : ∀ r > 0, ∀ s > 0, ∀ u w,
      P ((r+s)/2) ((u+w)/2) ≤ (P r u + P s w)/2)
    (hh : ∀ r > 0, ∀ z, P (2*r) (2*z) = 2 * P r z)
    (hm : ∀ r s, 0 < r → r < s → ∀ z, P r z < P s z)
    (hr : ∀ a > 0, 0 < radius a)
    (hrs : ∀ a b, 0 < a → 0 < b → radius (a+b) < radius a + radius b)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u w : ℝ) :
    P (radius (a+b)) (u+w) < P (radius a) u + P (radius b) w := by
  have hpos : 0 < (radius a + radius b)/2 := by
    exact div_pos (add_pos (hr a ha) (hr b hb)) (by linarith)
  have hs := hp (radius a) (hr a ha) (radius b) (hr b hb) u w
  have he := hh ((radius a+radius b)/2) hpos ((u+w)/2)
  have e1 : 2*((radius a+radius b)/2) = radius a+radius b := by ring
  have e2 : 2*((u+w)/2) = u+w := by ring
  rw [e1,e2] at he
  exact (hm _ _ (hr _ (add_pos ha hb)) (hrs a b ha hb) _).trans_le (by linarith)
end XuSchwarz
#print axioms XuSchwarz.perspective_strict_subadd

namespace XuSchwarz
theorem signedTripleSum_pos_of_perspective {N : ℕ} (hN : 3 ≤ N) (x v : Fin N → ℝ)
    (hx : StrictMono x) (P : ℝ → ℝ → ℝ) (radius : ℝ → ℝ)
    (hp : ∀ r > 0, ∀ s > 0, ∀ u w,
      P ((r+s)/2) ((u+w)/2) ≤ (P r u + P s w)/2)
    (hh : ∀ r > 0, ∀ z, P (2*r) (2*z) = 2 * P r z)
    (hm : ∀ r s, 0 < r → r < s → ∀ z, P r z < P s z)
    (hr : ∀ a > 0, 0 < radius a)
    (hrs : ∀ a b, 0 < a → 0 < b → radius (a+b) < radius a + radius b)
    (hf : ∀ r > 0, ∀ u, 0 < P r u) :
    0 < signedTripleSum N x v (fun a u => (P (radius a) u)⁻¹) := by
  apply signedTripleSum_pos hN x v hx
  · intro a ha u
    exact inv_pos.mpr (hf _ (hr a ha) u)
  · intro a b ha hb u w
    simp only [inv_inv]
    exact perspective_strict_subadd P radius hp hh hm hr hrs ha hb u w
end XuSchwarz
#print axioms XuSchwarz.signedTripleSum_pos_of_perspective
