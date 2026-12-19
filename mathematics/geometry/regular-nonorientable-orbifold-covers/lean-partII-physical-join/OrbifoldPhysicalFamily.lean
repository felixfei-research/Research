import OrbifoldRelative
import OrbifoldPhysical

open Function Set OrbifoldRelative
open scoped Topology
namespace OrbifoldPhysical
local notation "Alt" => fun n : ℕ => alternatingGroup (Fin n)
universe u v w
variable {X : Type u} {Z : Type v} [MetricSpace X] [MetricSpace Z]

theorem actual_relative_partII_physical_family
    (K G : Subgroup (X ≃ᵢ X)) (hKG : K≤G) (hGK : G≤K.normalizer)
    [(K.subgroupOf G).FiniteIndex]
    (m : ℕ) (hm : 2≤m) (chartK : K ≃* SurfaceAny m)
    (σ : (X ≃ᵢ X)→* Multiplicative (ZMod 2)) (hor : ∃ a : K, σ a.val≠1)
    (hTF : ∀ x∈K, ∀ p : ℕ, 0<p → x^p=1 → x=1)
    [Finite (((chosenB K).normalizer : Subgroup (X ≃ᵢ X)) ⧸ (chosenB K).subgroupOf (chosenB K).normalizer)]
    (chartB : (chosenB K).subgroupOf (chosenB K).normalizer ≃* OrbifoldFiveSquare.Surface (enlargedParam m))
    (hAut : ∀ n : ℕ, 8≤n → Nonempty (MulAut (Alt n) ≃* Equiv.Perm (Fin n)))
    (hSimple : ∀ n : ℕ, 8≤n → IsSimpleGroup (Alt n))
    (hNEC : ∀ u : OrbifoldBad.PrimeOver ((chosenB K).subgroupOf (chosenB K).normalizer),
      ∃ a b r : ℕ,
      Nonempty (OrbifoldBad.NECGeneratorData (OrbifoldBad.overPreimage
        ((chosenB K).subgroupOf (chosenB K).normalizer) u) a b r (Nat.card u.val)) ∧
      (a:ℝ)+b-2+r*(1-(Nat.card u.val:ℝ)⁻¹) =
        ((enlargedParam m+7:ℕ)-2:ℝ)/(Nat.card u.val))
    (hDeg : ∀ L : Subgroup (X ≃ᵢ X), L≤chosenB K → chosenB K≤L.normalizer → 0<L.relIndex (chosenB K) →
      ((chosenB K).subgroupOf L.normalizer).FiniteIndex ∧
        ((chosenB K).subgroupOf L.normalizer).index≤84*((enlargedParam m+7)-2))
    (base : OrbitCover (Y := Z) K)
    (realize : ∀ L : Subgroup (X ≃ᵢ X), L ≤ K → 0 < L.relIndex G →
      (∀ x ∈ L, ∀ n : ℕ, 0 < n → x^n = 1 → x = 1) →
      (∃ x ∈ L, σ x ≠ 1) → RealizedSurface.{u,w} L) :
    ∃ n₀ ≥ 8, ∃ L : ℕ → Subgroup (X ≃ᵢ X), Function.Injective L ∧
      ∀ j : ℕ, ∃ (hLK : L j ≤ K) (hNil : (L j).normalizer = G)
        (A : RealizedSurface.{u,w} (L j)),
        letI := A.metric
        let p := coveringProjection A.orbitCover base hLK
        Nonempty (((L j).normalizer ⧸ (descentHom A.orbitCover).ker) ≃* (A.carrier ≃ᵢ A.carrier)) ∧
        Surjective p ∧
        Surjective (descentHom A.orbitCover) ∧
        (descentHom A.orbitCover).ker = (L j).subgroupOf (L j).normalizer ∧
        (∀ g : (L j).normalizer, ∀ y, p (descentHom A.orbitCover g y) =
          relativePushforward A.orbitCover base (hNil ▸ hGK) g (p y)) ∧
        (∀ f : A.carrier ≃ᵢ A.carrier, (∀ y, p (f y) = p y) ↔ ∃ k : K,
          f = descentHom A.orbitCover ⟨k.val,hNil.symm ▸ hKG k.property⟩) ∧
        (∀ y y', p y = p y' → ∃ f : A.carrier ≃ᵢ A.carrier,
          (∀ y, p (f y) = p y) ∧ f y = y') ∧
        (L j).relIndex (chosenB K) = (Nat.card (Alt (n₀+j)))^((chosenB K).relIndex G) := by
  obtain ⟨hBK,_,_,_,n₀,hn₀,L,hinj,hL⟩ :=
    actual_relative_after_modfive_enlargement K G hKG hGK m hm chartK σ hor hTF chartB hAut hSimple hNEC hDeg
  refine ⟨n₀,hn₀,L,hinj,?_⟩
  intro j
  obtain ⟨hLB,hnorm,horL,hindex,htor,hBindex,_⟩ := hL j
  have hLK := hLB.trans hBK
  let A := realize (L j) hLK hindex htor horL
  letI := A.metric
  have h := actual_regular_cover_descent A.orbitCover base hLK hKG hnorm hGK
  refine ⟨hLK,hnorm,A,⟨actual_isometry_quotient A.orbitCover⟩,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,?_,hBindex⟩
  intro y y' hy
  exact actual_deck_transitive_on_fiber A.orbitCover base hLK (hnorm.symm ▸ hKG) (hnorm ▸ hGK) hy

#print axioms actual_relative_partII_physical_family
#print axioms actual_isometry_quotient
#print axioms actual_deck_transitive_on_fiber
end OrbifoldPhysical
