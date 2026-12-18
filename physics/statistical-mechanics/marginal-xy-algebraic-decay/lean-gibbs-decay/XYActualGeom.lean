import XYBootstrapFinal
import XYDistances
open Finset
noncomputable section
namespace MarginalXY

structure Geometry (n : ℕ) where
  d : Fin n → Fin n → ℝ
  symm : ∀ x y, d x y = d y x
  self : ∀ x, d x x = 0
  ge_one : ∀ x y, x ≠ y → 1 ≤ d x y
  triangle : ∀ x y z, d x z ≤ d x y+d y z
  ball : ∀ x (R : ℕ), ((univ : Finset (Fin n)).filter fun y => d x y ≤ R).card ≤ (2*R+1)^2

lemma Geometry.nonneg {n : ℕ} (G : Geometry n) (x y : Fin n) : 0 ≤ G.d x y := by
  by_cases h : x=y
  · subst y; rw [G.self]
  · exact zero_le_one.trans (G.ge_one x y h)

def latticeGeom {n : ℕ} (pos : Fin n ↪ ℤ × ℤ) : Geometry n where
  d x y := latticeDistance (pos x) (pos y)
  symm _ _ := lattice_symm _ _
  self _ := lattice_self _
  ge_one _ _ h := lattice_ge_one _ _ (fun he => h (pos.injective he))
  triangle _ _ _ := lattice_triangle _ _ _
  ball x R := by
    have hh := lattice_annulus_count (univ.map pos) (pos x) R
    have hc : ((univ : Finset (Fin n)).filter fun y => latticeDistance (pos x) (pos y) ≤ R).card ≤
        ((univ.map pos).filter fun z => latticeDistance z (pos x) ≤ R).card := by
      apply card_le_card_of_injOn pos _ pos.injective.injOn
      intro y hy
      exact mem_filter.mpr ⟨mem_map.mpr ⟨y,mem_univ _,rfl⟩,by
        rw [lattice_symm]; exact (mem_filter.mp hy).2⟩
    exact hc.trans hh

def torusGeom {n L : ℕ} (pos : Fin n ↪ Fin L × Fin L) : Geometry n where
  d x y := torusDistance (pos x) (pos y)
  symm _ _ := torus_symm _ _
  self _ := torus_self _
  ge_one _ _ h := torus_ge_one _ _ (fun he => h (pos.injective he))
  triangle _ _ _ := torus_triangle _ _ _
  ball x R := by
    have hh := torus_annulus_count (univ.map pos) (pos x) R
    have hc : ((univ : Finset (Fin n)).filter fun y => torusDistance (pos x) (pos y) ≤ R).card ≤
        ((univ.map pos).filter fun z => torusDistance (pos x) z ≤ R).card := by
      apply card_le_card_of_injOn pos _ pos.injective.injOn
      intro y hy
      exact mem_filter.mpr ⟨mem_map.mpr ⟨y,mem_univ _,rfl⟩,(mem_filter.mp hy).2⟩
    exact hc.trans hh

def radial {n : ℕ} (G : Geometry n) (x y : Fin n) := 1+G.d x y
def oriented {n : ℕ} (G : Geometry n) (x : Fin n) (p : Fin n × Fin n) :=
  if radial G x p.1 ≤ radial G x p.2 then p else p.swap

lemma oriented_injOn {n : ℕ} (G : Geometry n) (x : Fin n) :
    Set.InjOn (oriented G x) (bonds n : Set (Fin n × Fin n)) := by
  intro p hp q hq h
  have hp' : p.1 < p.2 := (mem_filter.mp hp).2
  have hq' : q.1 < q.2 := (mem_filter.mp hq).2
  unfold oriented at h
  split at h <;> split at h
  · exact h
  · have hf := congrArg Prod.fst h
    have hs := congrArg Prod.snd h
    change p.1 = q.2 at hf
    change p.2 = q.1 at hs
    rw [hf,hs] at hp'
    exact (not_lt_of_ge hq'.le hp').elim
  · have hf := congrArg Prod.fst h
    have hs := congrArg Prod.snd h
    change p.2 = q.1 at hf
    change p.1 = q.2 at hs
    rw [hf,hs] at hp'
    exact (not_lt_of_ge hq'.le hp').elim
  · exact Prod.swap_injective h

lemma oriented_radial_le {n : ℕ} (G : Geometry n) (x : Fin n) (p : Fin n × Fin n) :
    radial G x (oriented G x p).1 ≤ radial G x (oriented G x p).2 := by
  unfold oriented
  split
  · assumption
  · exact le_of_lt (lt_of_not_ge ‹_›)

lemma oriented_dist {n : ℕ} (G : Geometry n) (x : Fin n) (p : Fin n × Fin n) :
    G.d (oriented G x p).1 (oriented G x p).2 = G.d p.1 p.2 := by
  unfold oriented
  split
  · rfl
  · exact G.symm _ _

theorem oriented_pair_count {n : ℕ} (G : Geometry n) (x : Fin n) (P : Finset (Fin n × Fin n))
    (hP : P ⊆ bonds n) (R S : ℕ)
    (h : ∀ p ∈ P, G.d x (oriented G x p).1 ≤ R ∧
      G.d (oriented G x p).1 (oriented G x p).2 ≤ S) :
    P.card ≤ (2*R+1)^2*(2*S+1)^2 := by
  classical
  let Q := P.image (oriented G x)
  let U := univ.filter (fun u => G.d x u ≤ R)
  let T := fun u => univ.filter (fun v => G.d u v ≤ S)
  have hQ : Q.card = P.card :=
    card_image_of_injOn ((oriented_injOn G x).mono fun _ hp => hP hp)
  rw [← hQ]
  have hc := actual_pair_count Q U T ((2*S+1)^2) (fun p hp => by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact ⟨mem_filter.mpr ⟨mem_univ _,(h q hq).1⟩,
      mem_filter.mpr ⟨mem_univ _,(h q hq).2⟩⟩)
    (fun u _ => G.ball u S)
  exact hc.trans (Nat.mul_le_mul_right _ (G.ball x R))

#print axioms latticeGeom
#print axioms torusGeom
#print axioms oriented_pair_count

def pairSym {n : ℕ} (f : Fin n → Fin n → ℝ) (u v : Fin n) :=
  if u < v then f u v else f v u

lemma pairSym_oriented {n : ℕ} (G : Geometry n) (x : Fin n)
    (f : Fin n → Fin n → ℝ) (p : Fin n × Fin n) (hp : p ∈ bonds n) :
    pairSym f (oriented G x p).1 (oriented G x p).2 = f p.1 p.2 := by
  have h := (mem_filter.mp hp).2
  unfold oriented pairSym
  split
  · rfl
  · exact if_neg (not_lt_of_ge h.le)

lemma oriented_cosh {n : ℕ} (G : Geometry n) (x : Fin n)
    (a : Fin n → ℝ) (p : Fin n × Fin n) :
    Real.cosh (a (oriented G x p).1-a (oriented G x p).2) = Real.cosh (a p.1-a p.2) := by
  unfold oriented
  split
  · rfl
  · rw [show a p.swap.1-a p.swap.2 = -(a p.1-a p.2) by dsimp; ring,Real.cosh_neg]

theorem oriented_double_ball_count {n : ℕ} (G : Geometry n) (x : Fin n)
    (P : Finset (Fin n × Fin n)) (hP : P ⊆ bonds n) (R S : ℕ)
    (h : ∀ p ∈ P, G.d x (oriented G x p).1 ≤ R ∧ G.d x (oriented G x p).2 ≤ S) :
    (P.image (oriented G x)).card ≤ (2*R+1)^2*(2*S+1)^2 := by
  classical
  let U := univ.filter (fun u => G.d x u ≤ R)
  let T := univ.filter (fun v => G.d x v ≤ S)
  have hh : P.image (oriented G x) ⊆ U ×ˢ T := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(h q hq).1⟩,
      mem_filter.mpr ⟨mem_univ _,(h q hq).2⟩⟩
  refine (card_le_card hh).trans ?_
  rw [card_product]
  exact Nat.mul_le_mul (G.ball x R) (G.ball x S)

#print axioms oriented_double_ball_count
end MarginalXY
