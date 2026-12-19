import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

open Function Set
namespace OrbifoldPhysical
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Metric universal-cover data, stating only ordinary fiber, distance and
lifting facts for an isometric covering, not the normalizer identification. -/
structure OrbitCover (L : Subgroup (X ≃ᵢ X)) where
  π : X → Y
  onto : Surjective π
  orbit : ∀ x y, π x = π y ↔ ∃ l : L, l.val x = y
  distance : ∀ x y, dist (π x) (π y) = sInf (Set.range fun l : L => dist x (l.val y))
  lift : ∀ f : Y ≃ᵢ Y, ∃ g : X ≃ᵢ X, ∀ x, π (g x) = f (π x)
  deck : ∀ g : X ≃ᵢ X, (∀ x, π (g x) = π x) → g ∈ L

theorem normalizer_distance {L : Subgroup (X ≃ᵢ X)} (C : OrbitCover (Y:=Y) L)
    (g : L.normalizer) (x y : X) : dist (C.π (g.val x)) (C.π (g.val y)) = dist (C.π x) (C.π y) := by
  rw [C.distance, C.distance]
  congr 1
  ext r
  constructor
  · rintro ⟨l,rfl⟩
    let k : L := ⟨g.val⁻¹ * l.val * g.val, (Subgroup.mem_normalizer_iff''.mp g.property l.val).mp l.property⟩
    refine ⟨k,?_⟩
    change dist x (g.val.symm (l.val (g.val y))) = dist (g.val x) (l.val (g.val y))
    rw [← g.val.isometry.dist_eq x, g.val.apply_symm_apply]
  · rintro ⟨l,rfl⟩
    let k : L := ⟨g.val * l.val * g.val⁻¹, (Subgroup.mem_normalizer_iff.mp g.property l.val).mp l.property⟩
    refine ⟨k,?_⟩
    change dist (g.val x) (g.val (l.val (g.val.symm (g.val y)))) = dist x (l.val y)
    rw [g.val.symm_apply_apply, g.val.isometry.dist_eq]

noncomputable def descendFn {L : Subgroup (X ≃ᵢ X)} (C : OrbitCover (Y:=Y) L)
    (g : L.normalizer) (z : Y) : Y := C.π (g.val (C.onto z).choose)

theorem descendFn_π {L : Subgroup (X ≃ᵢ X)} (C : OrbitCover (Y:=Y) L)
    (g : L.normalizer) (x : X) : descendFn C g (C.π x) = C.π (g.val x) := by
  have h := normalizer_distance C g (C.onto (C.π x)).choose x
  rw [(C.onto (C.π x)).choose_spec,dist_self] at h
  exact dist_eq_zero.mp h

noncomputable def descend {L : Subgroup (X ≃ᵢ X)} (C : OrbitCover (Y:=Y) L)
    (g : L.normalizer) : Y ≃ᵢ Y where
  toEquiv := {
    toFun := descendFn C g
    invFun := descendFn C g⁻¹
    left_inv := by
      intro z; obtain ⟨x,rfl⟩ := C.onto z
      rw [descendFn_π,descendFn_π]
      exact congrArg C.π (g.val.symm_apply_apply x)
    right_inv := by
      intro z; obtain ⟨x,rfl⟩ := C.onto z
      rw [descendFn_π,descendFn_π]
      exact congrArg C.π (g.val.apply_symm_apply x) }
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro z w
    obtain ⟨x,rfl⟩ := C.onto z
    obtain ⟨y,rfl⟩ := C.onto w
    change dist (descendFn C g (C.π x)) (descendFn C g (C.π y)) = _
    rw [descendFn_π,descendFn_π,normalizer_distance]

noncomputable def descentHom {L : Subgroup (X ≃ᵢ X)} (C : OrbitCover (Y:=Y) L) :
    L.normalizer →* (Y ≃ᵢ Y) where
  toFun := descend C
  map_one' := by
    ext z
    obtain ⟨x,rfl⟩ := C.onto z
    exact descendFn_π C 1 x
  map_mul' := by
    intro a b
    ext z
    obtain ⟨x,rfl⟩ := C.onto z
    change descendFn C (a*b) (C.π x) = descendFn C a (descendFn C b (C.π x))
    rw [descendFn_π,descendFn_π,descendFn_π]
    rfl

theorem lift_normalizes {L : Subgroup (X ≃ᵢ X)} (C : OrbitCover (Y:=Y) L)
    (f : Y ≃ᵢ Y) (g : X ≃ᵢ X) (hg : ∀ x, C.π (g x) = f (C.π x)) : g ∈ L.normalizer := by
  rw [Subgroup.mem_normalizer_iff]
  intro l
  constructor
  · intro hl
    apply C.deck
    intro x
    change C.π (g (l (g.symm x))) = C.π x
    have hm : C.π (l (g.symm x)) = C.π (g.symm x) :=
      ((C.orbit (g.symm x) (l (g.symm x))).mpr ⟨⟨l,hl⟩,rfl⟩).symm
    rw [hg,hm, ← hg,g.apply_symm_apply]
  · intro hl
    apply C.deck
    intro x
    have hm : C.π ((g*l*g⁻¹) (g x)) = C.π (g x) :=
      ((C.orbit _ _).mpr ⟨⟨_,hl⟩,rfl⟩).symm
    change C.π (g (l (g.symm (g x)))) = C.π (g x) at hm
    rw [g.symm_apply_apply,hg,hg] at hm
    exact f.injective hm

theorem descent_surj {L : Subgroup (X ≃ᵢ X)} (C : OrbitCover (Y:=Y) L) :
    Surjective (descentHom C) := by
  intro f
  obtain ⟨g,hg⟩ := C.lift f
  let a : L.normalizer := ⟨g,lift_normalizes C f g hg⟩
  refine ⟨a,?_⟩
  ext z
  obtain ⟨x,rfl⟩ := C.onto z
  exact (descendFn_π C a x).trans (hg x)

theorem descent_ker {L : Subgroup (X ≃ᵢ X)} (C : OrbitCover (Y:=Y) L) :
    (descentHom C).ker = L.subgroupOf L.normalizer := by
  ext a
  change descentHom C a = 1 ↔ a.val ∈ L
  constructor
  · intro ha
    apply C.deck
    intro x
    have h := congrArg (fun f : Y ≃ᵢ Y => f (C.π x)) ha
    exact (descendFn_π C a x).symm.trans h
  · intro ha
    ext z
    obtain ⟨x,rfl⟩ := C.onto z
    exact (descendFn_π C a x).trans (((C.orbit x (a.val x)).mpr ⟨⟨a.val,ha⟩,rfl⟩).symm)

noncomputable def actual_isometry_quotient {L : Subgroup (X ≃ᵢ X)}
    (C : OrbitCover (Y:=Y) L) :
    L.normalizer ⧸ (descentHom C).ker ≃* (Y ≃ᵢ Y) :=
  QuotientGroup.quotientKerEquivOfSurjective (descentHom C) (descent_surj C)

variable {Z : Type*} [MetricSpace Z]
noncomputable def coveringProjection {L K : Subgroup (X ≃ᵢ X)}
    (A : OrbitCover (Y:=Y) L) (B : OrbitCover (Y:=Z) K) (hLK : L ≤ K) :
    Y → Z := fun y => B.π (A.onto y).choose

theorem coveringProjection_π {L K : Subgroup (X ≃ᵢ X)}
    (A : OrbitCover (Y:=Y) L) (B : OrbitCover (Y:=Z) K) (hLK : L ≤ K) (x : X) :
    coveringProjection A B hLK (A.π x) = B.π x := by
  obtain ⟨l,hl⟩ := (A.orbit _ _).mp (A.onto (A.π x)).choose_spec
  exact (B.orbit _ _).mpr ⟨⟨l.val,hLK l.property⟩,hl⟩

noncomputable def relativePushforward {L K : Subgroup (X ≃ᵢ X)}
    (A : OrbitCover (Y:=Y) L) (B : OrbitCover (Y:=Z) K)
    (hNK : L.normalizer ≤ K.normalizer) : L.normalizer →* (Z ≃ᵢ Z) :=
  (descentHom B).comp (Subgroup.inclusion hNK)

theorem exact_covering_deck_kernel {L K : Subgroup (X ≃ᵢ X)}
    (A : OrbitCover (Y:=Y) L) (B : OrbitCover (Y:=Z) K) (hLK : L ≤ K)
    (hNK : L.normalizer ≤ K.normalizer) (g : L.normalizer) :
    (∀ y, coveringProjection A B hLK (descentHom A g y) =
          coveringProjection A B hLK y) ↔ g.val ∈ K := by
  have hcomp (x : X) :
    coveringProjection A B hLK (descentHom A g (A.π x)) = B.π (g.val x) := by
    change coveringProjection A B hLK (descendFn A g (A.π x)) = _
    rw [descendFn_π,coveringProjection_π]
  constructor
  · intro h
    apply B.deck
    intro x
    exact (hcomp x).symm.trans ((h (A.π x)).trans (coveringProjection_π A B hLK x))
  · intro h y
    obtain ⟨x,rfl⟩ := A.onto y
    rw [hcomp,coveringProjection_π]
    exact ((B.orbit x (g.val x)).mpr ⟨⟨g.val,h⟩,rfl⟩).symm

/-- The actual two surface maps commute, the full upper group is the
normalizer quotient, and the covering-preserving subgroup is exactly the
descent of K. No geometric map or normalizer group equality is supplied as
an equivalence of quotient isometries. -/
theorem actual_regular_cover_descent {L K G : Subgroup (X ≃ᵢ X)}
    (A : OrbitCover (Y:=Y) L) (B : OrbitCover (Y:=Z) K)
    (hLK : L ≤ K) (hKG : K ≤ G) (hG : L.normalizer = G)
    (hGN : G ≤ K.normalizer) :
    Surjective (coveringProjection A B hLK) ∧
    Surjective (descentHom A) ∧
    (descentHom A).ker = L.subgroupOf L.normalizer ∧
    (∀ g : L.normalizer, ∀ y,
      coveringProjection A B hLK (descentHom A g y) =
        relativePushforward A B (hG ▸ hGN) g (coveringProjection A B hLK y)) ∧
    (∀ f : Y ≃ᵢ Y, (∀ y, coveringProjection A B hLK (f y) =
        coveringProjection A B hLK y) ↔ ∃ k : K,
      f = descentHom A ⟨k.val,hG.symm ▸ hKG k.property⟩) := by
  refine ⟨?_,descent_surj A,descent_ker A,?_,?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := B.onto z
    exact ⟨A.π x, coveringProjection_π A B hLK x⟩
  · intro g y
    obtain ⟨x,rfl⟩ := A.onto y
    change coveringProjection A B hLK (descendFn A g (A.π x)) =
      descendFn B (Subgroup.inclusion (hG ▸ hGN) g) (coveringProjection A B hLK (A.π x))
    rw [descendFn_π,coveringProjection_π,coveringProjection_π,descendFn_π]
    rfl
  · intro f
    obtain ⟨g,rfl⟩ := descent_surj A f
    rw [exact_covering_deck_kernel A B hLK (hG ▸ hGN)]
    constructor
    · intro hg
      exact ⟨⟨g.val,hg⟩,rfl⟩
    · rintro ⟨k,hk⟩
      have h := (descentHom A).map_mul g (⟨k.val,hG.symm ▸ hKG k.property⟩ : L.normalizer)⁻¹
      rw [hk, map_inv, mul_inv_cancel] at h
      have hmem : g * (⟨k.val,hG.symm ▸ hKG k.property⟩ : L.normalizer)⁻¹ ∈ (descentHom A).ker := h
      rw [descent_ker A] at hmem
      have hL : g.val * k.val⁻¹ ∈ L := hmem
      have hK := K.mul_mem (hLK hL) k.property
      simpa [mul_assoc] using hK
end OrbifoldPhysical

namespace OrbifoldPhysical
open Function
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- Regularity is exact transitivity of the deck action on every fiber of
the constructed projection. The two modes are the same realized orbits. -/
theorem actual_deck_transitive_on_fiber {L K : Subgroup (X ≃ᵢ X)}
    (A : OrbitCover (Y:=Y) L) (B : OrbitCover (Y:=Z) K) (hLK : L ≤ K)
    (hKN : K ≤ L.normalizer) (hNK : L.normalizer ≤ K.normalizer)
    {y y' : Y} (h : coveringProjection A B hLK y = coveringProjection A B hLK y') :
    ∃ f : Y ≃ᵢ Y, (∀ a, coveringProjection A B hLK (f a) = coveringProjection A B hLK a) ∧ f y = y' := by
  obtain ⟨x,rfl⟩ := A.onto y
  obtain ⟨x',rfl⟩ := A.onto y'
  rw [coveringProjection_π,coveringProjection_π] at h
  obtain ⟨k,hk⟩ := (B.orbit x x').mp h
  let g : L.normalizer := ⟨k.val,hKN k.property⟩
  refine ⟨descentHom A g,(exact_covering_deck_kernel A B hLK hNK g).mpr k.property,?_⟩
  exact (descendFn_π A g x).trans (congrArg A.π hk)

/-- Output of ordinary orbit-space realization at a specified subgroup,
with no full-isometry or covering-regularity conclusion as input. -/
structure RealizedSurface (L : Subgroup (X ≃ᵢ X)) where
  carrier : Type*
  metric : MetricSpace carrier
  orbitCover : @OrbitCover X carrier _ metric L

end OrbifoldPhysical
