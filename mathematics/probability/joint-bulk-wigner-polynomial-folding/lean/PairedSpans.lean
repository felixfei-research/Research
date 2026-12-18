import PairedCompression
open scoped InnerProductSpace
namespace GHW
variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]

theorem cyclicSpan_map (T : E →ₗ[ℂ] E) (A : α → E →ₗ[ℂ] E) (x : E) :
    (cyclicSpan A x).map T = Submodule.span ℂ (Set.range fun w => T (readWord A w x)) := by
  rw [cyclicSpan, Submodule.map_span, ← Set.range_comp]
  rfl

theorem paired_spans_core
    (A : α → E →L[ℂ] E) (x : E) (U V : Submodule ℂ E)
    (hU : U = cyclicSpan (fun a => (A a).toLinearMap) x)
    (hVU : V ≤ U)
    (hi : ∀ a v, v ∈ V → (compressCL U (A a)).adjoint v ∈ V) :
    cyclicSpan (fun a => (compressCL V (A a)).toLinearMap) (V.starProjection x) = V := by
  let C := fun a => compressCL U (A a)
  let Q := fun a => compressCL V (A a)
  have hQ (a : α) : Q a = compressCL V (C a) := (compressCL_nested hVU _).symm
  have hx : x ∈ U := hU ▸ Submodule.subset_span ⟨[],rfl⟩
  have hinv : ∀ a v, v ∈ U → A a v ∈ U := by
    rw [hU]
    exact cyclicSpan_inv _ _
  have ho (w : List α) :
      readWord (fun a => (Q a).toLinearMap) w (V.starProjection x) =
        V.starProjection (readWord (fun a => (A a).toLinearMap) w x) := by
    have hl (s : List α) (v : E) (hv : v ∈ V) :
        readWord (fun a => (C a).adjoint.toLinearMap) s v ∈ V := by
      induction s generalizing v with
      | nil => exact hv
      | cons a s ih => exact ih _ (hi a v hv)
    have hq (s : List α) (v : E) (hv : v ∈ V) :
        readWord (fun a => (Q a).toLinearMap) s v ∈ V := by
      induction s generalizing v with
      | nil => exact hv
      | cons a s ih => exact ih _ (V.starProjection_apply_mem _)
    let L := readWord (fun a => (Q a).toLinearMap) w (V.starProjection x)
    let R := V.starProjection (readWord (fun a => (A a).toLinearMap) w x)
    have hL : L ∈ V := hq _ _ (V.starProjection_apply_mem _)
    have hR : R ∈ V := V.starProjection_apply_mem _
    apply ext_inner_left ℂ
    intro z
    have hproj (u : E) (hu : u ∈ V) :
        ⟪V.starProjection z,u⟫_ℂ = ⟪z,u⟫_ℂ := by
      rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hu]
    change ⟪z,L⟫_ℂ = ⟪z,R⟫_ℂ
    rw [← hproj L hL, ← hproj R hR]
    let v := V.starProjection z
    have hv : v ∈ V := V.starProjection_apply_mem _
    have hword : readWord (fun a => (Q a).adjoint.toLinearMap) w.reverse v =
        readWord (fun a => (C a).adjoint.toLinearMap) w.reverse v := by
      simp only [hQ, compressCL_adjoint]
      exact proj_orbit_eq _ _ _ _ hi hv
    change ⟪v, L⟫_ℂ = ⟪v, R⟫_ℂ
    dsimp only [L, R]
    rw [word_inner_adjoint, hword]
    let k := readWord (fun a => (C a).adjoint.toLinearMap) w.reverse v
    have hk : k ∈ V := hl _ _ hv
    change ⟪k,V.starProjection x⟫_ℂ = ⟪v,V.starProjection (readWord (fun a => (A a).toLinearMap) w x)⟫_ℂ
    calc
      _ = ⟪k,x⟫_ℂ := by rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hk]
      _ = ⟪v,readWord (fun a => (C a).toLinearMap) w x⟫_ℂ := (word_inner_adjoint C w v x).symm
      _ = ⟪v,readWord (fun a => (A a).toLinearMap) w x⟫_ℂ :=
        congrArg (fun t : E => ⟪v,t⟫_ℂ) (proj_orbit_eq A x w U hinv hx)
      _ = _ := by rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hv]
  change Submodule.span ℂ (Set.range fun w => readWord (fun a => (Q a).toLinearMap) w (V.starProjection x)) = V
  simp_rw [ho]
  refine (cyclicSpan_map V.starProjection.toLinearMap (fun a => (A a).toLinearMap) x).symm.trans ?_
  rw [← hU]
  apply le_antisymm
  · rintro z ⟨u,_,rfl⟩
    exact V.starProjection_apply_mem _
  · intro z hz
    exact ⟨z, hVU hz, Submodule.starProjection_eq_self_iff.mpr hz⟩

end GHW
#print axioms GHW.paired_spans_core

namespace GHW
open scoped InnerProductSpace
variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]

theorem paired_spans_exact (A : α → E →L[ℂ] E) (x y : E) :
    let U := cyclicSpan (fun a => (A a).toLinearMap) x
    let C := fun a => compressCL U (A a)
    let l := U.starProjection y
    let V := cyclicSpan (fun a => (C a).adjoint.toLinearMap) l
    let Q := fun a => compressCL V (A a)
    cyclicSpan (fun a => (Q a).toLinearMap) (V.starProjection x) = V ∧
    cyclicSpan (fun a => (Q a).adjoint.toLinearMap) l = V := by
  dsimp only
  let U := cyclicSpan (fun a => (A a).toLinearMap) x
  let C := fun a => compressCL U (A a)
  let l := U.starProjection y
  let V := cyclicSpan (fun a => (C a).adjoint.toLinearMap) l
  let Q := fun a => compressCL V (A a)
  change cyclicSpan (fun a => (Q a).toLinearMap) (V.starProjection x) = V ∧
    cyclicSpan (fun a => (Q a).adjoint.toLinearMap) l = V
  have hi := cyclicSpan_inv (fun a => (C a).adjoint.toLinearMap) l
  have hv : V ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    suffices ∀ (s : List α) (z : E), z ∈ U →
      readWord (fun a => (C a).adjoint.toLinearMap) s z ∈ U from this t l (U.starProjection_apply_mem y)
    intro s z hz
    induction s generalizing z with
    | nil => exact hz
    | cons a s ih =>
      apply ih
      change (C a).adjoint z ∈ U
      rw [show (C a).adjoint = compressCL U (A a).adjoint from compressCL_adjoint U (A a)]
      exact U.starProjection_apply_mem _
  refine ⟨paired_spans_core A x U V rfl hv hi, ?_⟩
  have hl : l ∈ V := Submodule.subset_span ⟨[],rfl⟩
  have hQ (a : α) : Q a = compressCL V (C a) := (compressCL_nested hv _).symm
  have ho (w : List α) : readWord (fun a => (Q a).adjoint.toLinearMap) w l =
      readWord (fun a => (C a).adjoint.toLinearMap) w l := by
    simp only [hQ, compressCL_adjoint]
    exact proj_orbit_eq _ _ _ _ hi hl
  unfold cyclicSpan
  simp_rw [ho]
  rfl

end GHW
#print axioms GHW.paired_spans_exact
