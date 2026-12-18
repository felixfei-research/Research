import AABSafeguard
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

open SimpleGraph
namespace AABRepair

def leftSide {n : ℕ} (b : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v => b v = true

def rightSide {n : ℕ} (b : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v => b v = false

theorem left_right_card {n : ℕ} (b : Fin n → Bool) :
    (leftSide b).card+(rightSide b).card=n := by
  classical
  have hu : leftSide b ∪ rightSide b = Finset.univ := by
    ext v; cases hv : b v <;> simp [leftSide,rightSide,hv]
  have hd : Disjoint (leftSide b) (rightSide b) := by
    rw [Finset.disjoint_left]
    intro v hL hR
    have h₁ : b v = true := (Finset.mem_filter.mp hL).2
    have h₂ : b v = false := (Finset.mem_filter.mp hR).2
    rw [h₂] at h₁
    contradiction
  rw [← Finset.card_union_of_disjoint hd,hu,Finset.card_univ,Fintype.card_fin]

def balancedSide {r : ℕ} (v : Fin (r+1)) : Bool := decide (v.val < (r+1)/2)

theorem balanced_labels {n r : ℕ} (c : Fin n → Fin (r+1)) (hc : Function.Surjective c) :
    (r+1)/2 ≤ (leftSide (balancedSide ∘ c)).card ∧
    (r+1)/2 ≤ (rightSide (balancedSide ∘ c)).card := by
  classical
  let a := (r+1)/2
  have h₁ : a ≤ r+1 := by omega
  have h₂ : a+a ≤ r+1 := by omega
  let incL : Fin a → Fin (r+1) := fun x => ⟨x.val,lt_of_lt_of_le x.isLt h₁⟩
  let incR : Fin a → Fin (r+1) := fun x => ⟨x.val+a,by have := x.isLt; omega⟩
  let g : Fin (r+1) → Fin n := fun x => Classical.choose (hc x)
  have hg (x) : c (g x)=x := Classical.choose_spec (hc x)
  constructor
  · have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin a)))
        (t := leftSide (balancedSide ∘ c)) (g ∘ incL)
        (by intro i _; simp [leftSide,balancedSide,hg,incL,← show a=(r+1)/2 from rfl, i.isLt])
        (by
          intro i _ j _ hij
          have h' := congrArg c hij
          simp only [Function.comp_def,hg] at h'
          exact Fin.ext (congrArg (fun x : Fin (r+1) => x.val) h'))
    simpa [a] using h
  · have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin a)))
        (t := rightSide (balancedSide ∘ c)) (g ∘ incR)
        (by intro i _; simp [rightSide,balancedSide,hg,incR,← show a=(r+1)/2 from rfl])
        (by
          intro i _ j _ hij
          have h' := congrArg c hij
          simp only [Function.comp_def,hg] at h'
          have h'' : i.val+a=j.val+a := congrArg Fin.val h'
          exact Fin.ext (by omega))
    simpa [a] using h

/-- The cross pairs are ordered left-to-right, so every unordered edge is counted once. -/
noncomputable def unseenCut {n : ℕ} (U : SimpleGraph (Fin n)) (b : Fin n → Bool) : Finset (Fin n × Fin n) := by
  classical
  exact ((leftSide b).product (rightSide b)).filter fun uv => U.Adj uv.1 uv.2

def goodStart {n : ℕ} (δ : ℝ) (U : SimpleGraph (Fin n)) : Prop :=
    ∀ b : Fin n → Bool, δ * (leftSide b).card * (rightSide b).card / 2 ≤ (unseenCut U b).card

theorem cut_card_for_many_components {n R r : ℕ} {δ q : ℝ} {U : SimpleGraph (Fin n)}
    (good : goodStart δ U) (hδ : 0 ≤ δ) (hr : 1 ≤ r) (hqr : q*R < r)
    (c₀ : Fin n → Fin (R+1)) (g : Fin (R+1) → Fin (r+1))
    (h : Function.Surjective (g ∘ c₀)) :
    δ*n*(q*R)/8 < (unseenCut U (balancedSide ∘ g ∘ c₀)).card ∨ δ*n=0 := by
  classical
  let b := balancedSide ∘ g ∘ c₀
  have hB := balanced_labels (g ∘ c₀) h
  have hL : (r:ℝ)/2 ≤ (leftSide b).card := by
    have h' : r ≤ 2 * (leftSide b).card := by
      have hh : (r+1)/2 ≤ (leftSide b).card := hB.1
      omega
    have h'' : (r : ℝ) ≤ 2 * (leftSide b).card := by exact_mod_cast h'
    linarith
  have hR : (r:ℝ)/2 ≤ (rightSide b).card := by
    have h' : r ≤ 2 * (rightSide b).card := by
      have hh : (r+1)/2 ≤ (rightSide b).card := hB.2
      omega
    have h'' : (r : ℝ) ≤ 2 * (rightSide b).card := by exact_mod_cast h'
    linarith
  have suma : (leftSide b).card+(rightSide b).card=(n:ℝ) := by
    exact_mod_cast left_right_card b
  have hp : (n:ℝ)*r/4 ≤ (leftSide b).card * (rightSide b).card := by
    by_cases hle : (leftSide b).card ≤ (rightSide b).card
    · have hh : ((leftSide b).card:ℝ) ≤ (rightSide b).card := by exact_mod_cast hle
      have hh' : (n:ℝ)/2 ≤ (rightSide b).card := by linarith
      nlinarith only [mul_le_mul hL hh' (show 0≤(n:ℝ)/2 by positivity)
        (show 0≤((leftSide b).card:ℝ) by positivity)]
    · have hh : ((rightSide b).card:ℝ) ≤ (leftSide b).card := by exact_mod_cast le_of_not_ge hle
      have hh' : (n:ℝ)/2 ≤ (leftSide b).card := by linarith
      nlinarith only [mul_le_mul hR hh' (show 0≤(n:ℝ)/2 by positivity)
        (show 0≤((rightSide b).card:ℝ) by positivity)]
  by_cases hzero : δ*(n:ℝ)=0
  · exact Or.inr hzero
  · apply Or.inl
    have hpos : 0 < δ*(n:ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hzero)
    have h' := mul_lt_mul_of_pos_left hqr hpos
    have hh := mul_le_mul_of_nonneg_left hp hδ
    have := good b
    nlinarith only [h',hh,this]

theorem many_components_entail_missed_cut {n R r : ℕ} (c₀ : Fin n → Fin (R+1))
    (g : Fin (R+1) → Fin (r+1)) (U : SimpleGraph (Fin n))
    (acceptedMark : Fin n × Fin n → Prop)
    (hconn : ∀ uv, acceptedMark uv → (g ∘ c₀) uv.1 = (g ∘ c₀) uv.2) :
    ∃ f : Fin (R+1) → Bool, (∀ uv ∈ unseenCut U (f ∘ c₀), ¬acceptedMark uv) ∧
      f = balancedSide ∘ g := by
  classical
  refine ⟨balancedSide ∘ g,?_ ,rfl⟩
  intro uv hmem haq
  have h := (Finset.mem_filter.mp hmem).1
  obtain ⟨hl,hr⟩ := Finset.mem_product.mp h
  have h₁ := (Finset.mem_filter.mp hl).2
  have h₂ := (Finset.mem_filter.mp hr).2
  change balancedSide ((g ∘ c₀) uv.1) = true at h₁
  change balancedSide ((g ∘ c₀) uv.2) = false at h₂
  rw [hconn uv haq] at h₁
  rw [h₂] at h₁
  contradiction

end AABRepair
