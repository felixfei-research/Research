import RobinSmoothGeometry
import RobinNormalizedDomain

open Set Filter Topology
open scoped BigOperators

noncomputable section
namespace RobinSmoothing
open RobinThin

abbrev Face (k : ℕ) := Bool ⊕ ((Fin (k+2) × Bool) ⊕ (Bool × Bool × Bool))

def sign (b : Bool) : ℝ := if b then 1 else -1

def axial (k : ℕ) : ThinPoint k →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ _

def transverse (k : ℕ) (j : Fin (k+2)) : ThinPoint k →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin (k+2) => ℝ) j).comp (ContinuousLinearMap.snd ℝ ℝ _)

@[simp] theorem axial_apply (k : ℕ) (z : ThinPoint k) : axial k z = z.1 := rfl
@[simp] theorem transverse_apply (k : ℕ) (j : Fin (k+2)) (z : ThinPoint k) :
    transverse k j z = z.2 j := rfl

def thinWallLinear (k : ℕ) (D ε : ℝ) : Face k → ThinPoint k →L[ℝ] ℝ
  | .inl s => sign s • axial k
  | .inr (.inl (j,s)) => sign s • transverse k j
  | .inr (.inr (s,τ,σ)) => sign s • (transverse k 0 + sign τ • transverse k 1) +
      (ε/(5*D)*sign σ) • axial k

def thinWallOffset (k : ℕ) (D ε : ℝ) : Face k → ℝ
  | .inl _ => D/2
  | .inr (.inl _) => ε
  | .inr (.inr _) => 2*ε

def thinWallFamily (k : ℕ) (D ε : ℝ) : WallFamily (Face k) (ThinPoint k) where
  linear := thinWallLinear k D ε
  offset := thinWallOffset k D ε
  separates := by
    intro x y h
    by_contra! hall
    apply h
    apply Prod.ext
    · simpa [thinWallLinear,sign] using hall (.inl true)
    · ext j
      simpa [thinWallLinear,sign] using hall (.inr (.inl (j,true)))

theorem thin_wall_margin (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) :
    ∀ j, min (D/2) ε ≤ (thinWallFamily k D ε).offset j := by
  intro j
  rcases j with j|j
  · exact min_le_left _ _
  · rcases j with j|j
    · exact min_le_right _ _
    · exact (min_le_right _ _).trans (by change ε≤2*ε; linarith)

theorem all_sign_lt_iff (x c : ℝ) : (∀ s, sign s*x<c) ↔ |x|<c := by
  constructor
  · intro hh
    rw [abs_lt]
    have h1 := hh true
    have h2 := hh false
    simp [sign] at h1 h2
    exact ⟨by linarith,h1⟩
  · intro hx s
    cases s
    · simp only [sign,Bool.false_eq_true,ite_false,neg_one_mul]
      exact (abs_lt.mp hx).1 |> neg_lt.mpr
    · simpa [sign] using (abs_lt.mp hx).2

theorem cuts_with_signs (x y c t : ℝ) (ht : 0≤t) :
    (∀ s σ, sign s * y + t*sign σ*x < c) ↔ |y| < c-t*|x| := by
  constructor
  · intro h
    have h' (σ : Bool) : |y| < c-t*sign σ*x :=
      (all_sign_lt_iff y _).mp (fun s => by linarith [h s σ])
    rcases le_or_gt 0 x with hpos|hneg
    · rw [abs_of_nonneg hpos]
      have hm := h' true
      simp [sign] at hm
      linarith
    · rw [abs_of_neg hneg]
      have hm := h' false
      simp [sign] at hm
      linarith
  · intro h s σ
    have hs : sign s*y≤|y| := by cases s <;> simp [sign,neg_le_abs,le_abs_self]
    have hσ : sign σ*x≤|x| := by cases σ <;> simp [sign,neg_le_abs,le_abs_self]
    have ht' := mul_le_mul_of_nonneg_left hσ ht
    linarith

theorem thin_real_polytope (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) :
    polytope (thinWallFamily k D ε) = thinCutCube k D ε := by
  ext x
  have hτ : 0≤ε/(5*D) := by positivity
  simp only [polytope,mem_setOf_eq,thinWallFamily,wall,Sum.forall]
  change (∀ s, sign s*x.1-D/2<0) ∧
      (∀ z : Fin (k+2) × Bool, sign z.2*(x.2 z.1)-ε<0) ∧
      (∀ z : Bool × Bool × Bool, sign z.1*(x.2 0+sign z.2.1*x.2 1) +
        ε/(5*D)*sign z.2.2*x.1-2*ε<0) ↔ _
  have hx : (∀ s, sign s*x.1-D/2<0) ↔ |x.1|<D/2 := by
    simp only [sub_lt_zero,all_sign_lt_iff]
  have hy : (∀ z : Fin (k+2) × Bool, sign z.2*(x.2 z.1)-ε<0) ↔
      (∀ j, |x.2 j|<ε) := by
    simp only [Prod.forall,sub_lt_zero,all_sign_lt_iff]
  have hE (τ : Bool) :
      |x.2 0+sign τ*x.2 1| < 2*ε - ε/(5*D)*|x.1| ↔
      |x.2 0+sign τ*x.2 1| < ε*(2-shape D x.1) := by
    have hh : 2*ε - ε/(5*D)*|x.1| = ε*(2-shape D x.1) := by
      unfold shape
      ring
    rw [hh]
  have hz : (∀ z : Bool × Bool × Bool, sign z.1*(x.2 0+sign z.2.1*x.2 1) +
        ε/(5*D)*sign z.2.2*x.1-2*ε<0) ↔
      (|x.2 0+x.2 1|<ε*(2-shape D x.1) ∧ |x.2 0-x.2 1|<ε*(2-shape D x.1)) := by
    simp only [Prod.forall, sub_lt_zero]
    constructor
    · intro h
      have hh (τ : Bool) := (hE τ).mp ((cuts_with_signs x.1 _ _ _ hτ).mp (fun s σ => h s τ σ))
      simpa [sign,sub_eq_add_neg] using And.intro (hh true) (hh false)
    · intro h s τ σ
      refine (cuts_with_signs x.1 _ _ _ hτ).mpr ((hE τ).mpr ?_) s σ
      cases τ
      · simpa [sign,sub_eq_add_neg] using h.2
      · simpa [sign] using h.1
  rw [hx,hy,hz]
  rfl

end RobinSmoothing
