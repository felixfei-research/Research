import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Complex.Basic

namespace GHW
variable {α V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Apply letters in the order of the list. -/
def readWord (A : α → V →ₗ[ℂ] V) : List α → V →ₗ[ℂ] V
  | [] => LinearMap.id
  | a::w => (readWord A w).comp (A a)

theorem readWord_append (A : α → V →ₗ[ℂ] V) (w t : List α) (v : V) :
    readWord A (w ++ t) v = readWord A t (readWord A w v) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih => exact ih (A a v)

def observe (A : α → V →ₗ[ℂ] V) (f : V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] (List α → ℂ) where
  toFun v w := f (readWord A w v)
  map_add' x y := by ext w; simp
  map_smul' c x := by ext w; simp

def residualShift (a : α) : (List α → ℂ) →ₗ[ℂ] (List α → ℂ) where
  toFun f w := f (a::w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem observe_shift (A : α → V →ₗ[ℂ] V) (f : V →ₗ[ℂ] ℂ) (a : α) (v : V) :
    residualShift a (observe A f v) = observe A f (A a v) := by
  ext w
  rfl

def residualSpace (A : α → V →ₗ[ℂ] V) (f : V →ₗ[ℂ] ℂ) (b : V) :
    Submodule ℂ (List α → ℂ) :=
  Submodule.span ℂ (Set.range fun w => observe A f (readWord A w b))

theorem residual_shift_mem (A : α → V →ₗ[ℂ] V) (f : V →ₗ[ℂ] ℂ)
    (b : V) (a : α) {u : List α → ℂ} (hu : u ∈ residualSpace A f b) :
    residualShift a u ∈ residualSpace A f b := by
  refine Submodule.span_induction
    (p := fun u _ => residualShift a u ∈ residualSpace A f b) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨w, rfl⟩
    rw [observe_shift, ← show readWord A [a] (readWord A w b) = A a (readWord A w b) from rfl,
      ← readWord_append]
    exact Submodule.subset_span ⟨w ++ [a], rfl⟩
  · change residualShift a 0 ∈ residualSpace A f b
    rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro s x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

def residualAction (A : α → V →ₗ[ℂ] V) (f : V →ₗ[ℂ] ℂ)
    (b : V) (a : α) : residualSpace A f b →ₗ[ℂ] residualSpace A f b where
  toFun u := ⟨residualShift a u, residual_shift_mem A f b a u.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def residualStart (A : α → V →ₗ[ℂ] V) (f : V →ₗ[ℂ] ℂ) (b : V) : residualSpace A f b :=
  ⟨observe A f b, Submodule.subset_span ⟨[], rfl⟩⟩

def residualOutput (A : α → V →ₗ[ℂ] V) (f : V →ₗ[ℂ] ℂ) (b : V) :
    residualSpace A f b →ₗ[ℂ] ℂ where
  toFun v := v.val []
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem residual_read (A : α → V →ₗ[ℂ] V) (f : V →ₗ[ℂ] ℂ) (b : V)
    (t : List α) (u : residualSpace A f b) (w : List α) :
    (readWord (residualAction A f b) t u).val w = u.val (t ++ w) := by
  induction t generalizing u w with
  | nil => rfl
  | cons a t ih => exact ih (residualAction A f b a u) w

theorem residual_preserves (A : α → V →ₗ[ℂ] V) (f : V →ₗ[ℂ] ℂ) (b : V)
    (w : List α) :
    residualOutput A f b (readWord (residualAction A f b) w (residualStart A f b)) =
      f (readWord A w b) := by
  change (readWord (residualAction A f b) w (residualStart A f b)).val [] = _
  rw [residual_read, List.append_nil]
  rfl

theorem residual_observable (A : α → V →ₗ[ℂ] V) (f : V →ₗ[ℂ] ℂ) (b : V)
    (u : residualSpace A f b)
    (h : ∀ w, residualOutput A f b (readWord (residualAction A f b) w u) = 0) : u = 0 := by
  apply Subtype.ext
  funext w
  have h' := h w
  change (readWord (residualAction A f b) w u).val [] = 0 at h'
  simpa only [residual_read, List.append_nil] using h'

theorem residual_le_range (A : α → V →ₗ[ℂ] V) (f : V →ₗ[ℂ] ℂ) (b : V) :
    residualSpace A f b ≤ LinearMap.range (observe A f) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact ⟨readWord A w b,rfl⟩

end GHW
#print axioms GHW.residual_preserves
#print axioms GHW.residual_observable
#print axioms GHW.residual_le_range
