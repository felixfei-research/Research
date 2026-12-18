import GWNoACCavity
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Prod

open scoped BigOperators ENNReal
open Set Filter Topology MeasureTheory Finset
noncomputable section
namespace GWNoAC

/-- Prefix-closed rooted tree with children labeled in preorder by natural
numbers, keeping the actual finite, potentially unbounded child count. -/
def existsVertex (K : List ℕ→ℕ) : List ℕ→Prop
  | [] => True
  | i::xs => i<K [] ∧ existsVertex (fun ys=>K (i::ys)) xs

theorem vertex_append_child (K : List ℕ→ℕ) (p : List ℕ) (i : ℕ) :
    existsVertex K (p++[i]) ↔ existsVertex K p ∧ i<K p := by
  induction p generalizing K with
  | nil => simp [existsVertex]
  | cons a xs ih =>
    change (a<K [] ∧ existsVertex (fun ys=>K (a::ys)) (xs++[i])) ↔
      (a<K [] ∧ existsVertex (fun ys=>K (a::ys)) xs) ∧ i<K (a::xs)
    rw [ih]; tauto

def parentContribution (back : List ℕ→ℂ) (p : List ℕ) : ℂ :=
  if p=[] then 0 else back p

theorem real_of_schur (a g : ℂ) (ha : a.im=0) (h : a*g = -1) : g.im=0 := by
  have hn : a.re≠0 := by
    intro hh
    have hh2 : a=0 := Complex.ext (by simpa using hh) (by simpa using ha)
    simp [hh2] at h
  have hEq := congrArg Complex.im h
  simp [Complex.mul_im,ha] at hEq
  exact hEq.resolve_left hn

theorem full_diagonal_real (K : List ℕ→ℕ) (E : ℝ) (front back diag : List ℕ→ℂ)
    (fReal : ∀ p,existsVertex K p→(front p).im=0)
    (backEq : ∀ p i,existsVertex K p→i<K p→
      (((E:ℂ)+parentContribution back p)+∑ j ∈ (range (K p)).erase i,front (p++[j]))*
        back (p++[i]) = -1)
    (diagEq : ∀ p,existsVertex K p→
      (((E:ℂ)+parentContribution back p)+∑ j ∈ range (K p),front (p++[j]))*diag p = -1) :
    ∀ p,existsVertex K p→(diag p).im=0 := by
  have hb (p : List ℕ) (hp : existsVertex K p) : (parentContribution back p).im=0 := by
    induction p using List.reverseRecOn with
    | nil => simp [parentContribution]
    | append_singleton p i ih =>
      obtain ⟨hp',hi⟩ := (vertex_append_child K p i).mp hp
      have hs (j : ℕ) (hj : j∈(range (K p)).erase i) : (front (p++[j])).im=0 :=
        fReal _ ((vertex_append_child K p j).mpr ⟨hp',mem_range.mp (mem_of_mem_erase hj)⟩)
      have he : (((E:ℂ)+parentContribution back p)+∑ j ∈ (range (K p)).erase i,front (p++[j])).im=0 := by
        simp [Complex.add_im,ih hp',show (∑ j ∈ (range (K p)).erase i,front (p++[j])).im =
          ∑ j ∈ (range (K p)).erase i,(front (p++[j])).im from map_sum Complex.imAddGroupHom _ _,
          sum_eq_zero hs]
      have hg := real_of_schur _ _ he (backEq p i hp' hi)
      simpa [parentContribution] using hg
  intro p hp
  have hs (j : ℕ) (hj : j∈range (K p)) : (front (p++[j])).im=0 :=
    fReal _ ((vertex_append_child K p j).mpr ⟨hp,mem_range.mp hj⟩)
  have he : (((E:ℂ)+parentContribution back p)+∑ j ∈ range (K p),front (p++[j])).im=0 := by
    simp [Complex.add_im,hb p hp,show (∑ j ∈ range (K p),front (p++[j])).im =
      ∑ j ∈ range (K p),(front (p++[j])).im from map_sum Complex.imAddGroupHom _ _,sum_eq_zero hs]
  exact real_of_schur _ _ he (diagEq p hp)

theorem forward_real_of_annealed_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Set Ω) (hmA : MeasurableSet A)
    (front : Ω→ℂ) (hmF : Measurable front)
    (ν : Measure ℂ) (hν : ∀ᵐ z ∂ν,z.im=0)
    (law : Measure.map front (P.restrict A)=(P A) • ν) :
    ∀ᵐ ω ∂P,ω∈A→(front ω).im=0 := by
  have hz : ν {z | z.im≠0}=0 := ae_iff.mp hν
  have ha : ∀ᵐ ω ∂P.restrict A,(front ω).im=0 := by
    rw [←ae_map_iff hmF.aemeasurable realLine_measurable,law]
    apply ae_iff.mpr
    simp [Measure.smul_apply,hz,smul_eq_mul]
  exact (ae_restrict_iff' hmA).mp ha

#print axioms full_diagonal_real
#print axioms forward_real_of_annealed_law
end GWNoAC
