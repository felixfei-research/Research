import Residual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
open scoped InnerProductSpace
namespace GHW
variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def cyclicSpan (A : α → E →ₗ[ℂ] E) (x : E) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range fun w => readWord A w x)

theorem cyclicSpan_inv (A : α → E →ₗ[ℂ] E) (x : E) (a : α) (v : E)
    (hv : v ∈ cyclicSpan A x) : A a v ∈ cyclicSpan A x := by
  refine Submodule.span_induction (p := fun v _ => A a v ∈ cyclicSpan A x) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨w,rfl⟩
    exact Submodule.subset_span ⟨w ++ [a], readWord_append A w [a] x⟩
  · change A a 0 ∈ cyclicSpan A x
    rw [map_zero]
    exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    rw [map_smul]
    exact Submodule.smul_mem _ _ hu

noncomputable def compressCL (U : Submodule ℂ E) (T : E →L[ℂ] E) : E →L[ℂ] E :=
  U.starProjection.comp (T.comp U.starProjection)

theorem proj_orbit_eq (A : α → E →L[ℂ] E) (x : E) (w : List α)
    (U : Submodule ℂ E)
    (hinv : ∀ a v, v ∈ U → A a v ∈ U)
    (hx : x ∈ U) :
    readWord (fun a => (compressCL U (A a)).toLinearMap) w x =
      readWord (fun a => (A a).toLinearMap) w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have ha : A a x ∈ U := hinv a x hx
    simp only [readWord, LinearMap.comp_apply, compressCL, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.mpr hx,
      Submodule.starProjection_eq_self_iff.mpr ha]
    exact ih (A a x) ha

variable [CompleteSpace E]
theorem word_inner_adjoint (A : α → E →L[ℂ] E) (w : List α) (x y : E) :
    ⟪x, readWord (fun a => (A a).toLinearMap) w y⟫_ℂ =
      ⟪readWord (fun a => (A a).adjoint.toLinearMap) w.reverse x, y⟫_ℂ := by
  induction w generalizing x y with
  | nil => rfl
  | cons a w ih =>
    simp only [readWord, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      List.reverse_cons, readWord_append]
    rw [ih, ← ContinuousLinearMap.adjoint_inner_left]
    rfl

end GHW
#print axioms GHW.cyclicSpan_inv
#print axioms GHW.proj_orbit_eq
#print axioms GHW.word_inner_adjoint

namespace GHW
open scoped InnerProductSpace
variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]

theorem proj_adjoint (U : Submodule ℂ E) : U.starProjection.adjoint = U.starProjection := by
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left, Submodule.inner_starProjection_left_eq_right]

theorem compressCL_adjoint (U : Submodule ℂ E) (T : E →L[ℂ] E) :
    (compressCL U T).adjoint = compressCL U T.adjoint := by
  simp only [compressCL, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc, proj_adjoint]

theorem paired_compression_words (A : α → E →L[ℂ] E) (x y : E) (w : List α) :
    let U := cyclicSpan (fun a => (A a).toLinearMap) x
    let C := fun a => compressCL U (A a)
    let l := U.starProjection y
    let V := cyclicSpan (fun a => (C a).adjoint.toLinearMap) l
    let Q := fun a => compressCL V (C a)
    ⟪l, readWord (fun a => (Q a).toLinearMap) w (V.starProjection x)⟫_ℂ =
      ⟪y, readWord (fun a => (A a).toLinearMap) w x⟫_ℂ := by
  dsimp only
  let U := cyclicSpan (fun a => (A a).toLinearMap) x
  let C := fun a => compressCL U (A a)
  let l := U.starProjection y
  let V := cyclicSpan (fun a => (C a).adjoint.toLinearMap) l
  let Q := fun a => compressCL V (C a)
  change ⟪l, readWord (fun a => (Q a).toLinearMap) w (V.starProjection x)⟫_ℂ = _
  have hl : l ∈ V := Submodule.subset_span ⟨[],rfl⟩
  have hx : x ∈ U := Submodule.subset_span ⟨[],rfl⟩
  have hp : readWord (fun a => (Q a).adjoint.toLinearMap) w.reverse l =
      readWord (fun a => (C a).adjoint.toLinearMap) w.reverse l := by
    simp only [Q, compressCL_adjoint]
    apply proj_orbit_eq _ _ _ _ _ hl
    exact cyclicSpan_inv _ _
  rw [word_inner_adjoint, hp]
  have hm : readWord (fun a => (C a).adjoint.toLinearMap) w.reverse l ∈ V :=
    Submodule.subset_span ⟨w.reverse, rfl⟩
  rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hm,
    ← word_inner_adjoint, proj_orbit_eq A x w U (cyclicSpan_inv _ _) hx]
  have hU : readWord (fun a => (A a).toLinearMap) w x ∈ U :=
    Submodule.subset_span ⟨w, rfl⟩
  exact (Submodule.inner_starProjection_left_eq_right U _ _).trans (by
    rw [Submodule.starProjection_eq_self_iff.mpr hU])

end GHW
#print axioms GHW.paired_compression_words

namespace GHW
open scoped InnerProductSpace
variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]

theorem compressCL_nested {U V : Submodule ℂ E} (h : V ≤ U) (A : E →L[ℂ] E) :
    compressCL V (compressCL U A) = compressCL V A := by
  have h1 : U.starProjection.comp V.starProjection = V.starProjection := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (h (V.starProjection_apply_mem x))
  calc
    compressCL V (compressCL U A) =
        (V.starProjection.comp U.starProjection).comp (A.comp (U.starProjection.comp V.starProjection)) := by
      simp only [compressCL, ContinuousLinearMap.comp_assoc]
    _ = _ := by rw [Submodule.starProjection_comp_starProjection_of_le h, h1]; rfl

theorem paired_compression_words_exact (A : α → E →L[ℂ] E) (x y : E) (w : List α) :
    let U := cyclicSpan (fun a => (A a).toLinearMap) x
    let C := fun a => compressCL U (A a)
    let l := U.starProjection y
    let V := cyclicSpan (fun a => (C a).adjoint.toLinearMap) l
    ⟪l, readWord (fun a => (compressCL V (A a)).toLinearMap) w (V.starProjection x)⟫_ℂ =
      ⟪y, readWord (fun a => (A a).toLinearMap) w x⟫_ℂ := by
  dsimp only
  let U := cyclicSpan (fun a => (A a).toLinearMap) x
  let C := fun a => compressCL U (A a)
  let l := U.starProjection y
  let V := cyclicSpan (fun a => (C a).adjoint.toLinearMap) l
  change ⟪l, readWord (fun a => (compressCL V (A a)).toLinearMap) w (V.starProjection x)⟫_ℂ = _
  have hv : V ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    have hcompress (a : α) (z : E) : (C a).adjoint z ∈ U := by
      rw [show (C a).adjoint = compressCL U (A a).adjoint from compressCL_adjoint U (A a)]
      simp only [compressCL, ContinuousLinearMap.comp_apply]
      exact U.starProjection_apply_mem _
    have hword (s : List α) (z : E) (hz : z ∈ U) :
        readWord (fun a => (C a).adjoint.toLinearMap) s z ∈ U := by
      induction s generalizing z with
      | nil => exact hz
      | cons a s ih => exact ih _ (hcompress a z)
    exact hword t l (U.starProjection_apply_mem y)
  have hh := paired_compression_words A x y w
  change ⟪l, readWord (fun a => (compressCL V (C a)).toLinearMap) w (V.starProjection x)⟫_ℂ = _ at hh
  simpa only [C, compressCL_nested hv] using hh

end GHW
#print axioms GHW.paired_compression_words_exact
