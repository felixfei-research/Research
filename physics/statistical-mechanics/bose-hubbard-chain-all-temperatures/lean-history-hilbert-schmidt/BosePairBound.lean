import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Tactic

open scoped BigOperators
noncomputable section
namespace BoseTransfer

abbrev PairConfig (Q₁ Q₂ : ℕ) := Fin (Q₁+1) × Fin (Q₂+1)

def site (U μ : ℝ) (n : ℕ) : ℝ := U/2*n*(n-1)-μ*n

def ladderWeight (p q : ℕ) : ℝ := Real.sqrt ((p+1:ℝ)*(q+1:ℝ))

theorem ladderWeight_le (p q : ℕ) :
    ladderWeight p q ≤ ((p:ℝ) + q + 2)/2 := by
  have hn : 0 ≤ (p:ℝ)+1 := by positivity
  have hm : 0 ≤ (q:ℝ)+1 := by positivity
  have hN := Real.sq_sqrt (mul_nonneg hn hm)
  have hS := Real.sqrt_nonneg ((p+1:ℝ)*(q+1:ℝ))
  have hB : 0 ≤ ((p:ℝ)+q+2)/2 := by positivity
  by_contra! h
  have hh := mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt ((p+1:ℝ)*(q+1:ℝ))+((p:ℝ)+q+2)/2 by linarith)
  unfold ladderWeight at h hh
  nlinarith [sq_nonneg ((p:ℝ)-q)]

def plusShift {Q₁ Q₂ : ℕ} (p : Fin Q₁ × Fin Q₂) : PairConfig Q₁ Q₂ :=
  (p.1.succ,p.2.succ)
def minusShift {Q₁ Q₂ : ℕ} (p : Fin Q₁ × Fin Q₂) : PairConfig Q₁ Q₂ :=
  (p.1.castSucc,p.2.castSucc)

theorem plusShift_inj {Q₁ Q₂ : ℕ} : Function.Injective (plusShift (Q₁:=Q₁) (Q₂:=Q₂)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  exact Prod.ext (Fin.succ_inj.mp (congrArg Prod.fst h)) (Fin.succ_inj.mp (congrArg Prod.snd h))
theorem minusShift_inj {Q₁ Q₂ : ℕ} : Function.Injective (minusShift (Q₁:=Q₁) (Q₂:=Q₂)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  exact Prod.ext (Fin.castSucc_inj.mp (congrArg Prod.fst h)) (Fin.castSucc_inj.mp (congrArg Prod.snd h))

def pairQuadratic {Q₁ Q₂ : ℕ} (J : ℝ) (v : PairConfig Q₁ Q₂ → ℝ) : ℝ :=
  ∑ p : Fin Q₁ × Fin Q₂,
    (4*J*ladderWeight p.1.val p.2.val)*v (plusShift p)*v (minusShift p)

def diagonalEnergy {Q₁ Q₂ : ℕ} (U μ : ℝ) (v : PairConfig Q₁ Q₂ → ℝ) : ℝ :=
  ∑ p : PairConfig Q₁ Q₂, (site U μ p.1.val+site U μ p.2.val)*(v p)^2

def pairedForm {Q₁ Q₂ : ℕ} (U μ J : ℝ) (v : PairConfig Q₁ Q₂ → ℝ) : ℝ :=
  diagonalEnergy U μ v - pairQuadratic J v

theorem pairEdge_bound {Q₁ Q₂ : ℕ} (J : ℝ) (hJ : 0 ≤ J)
    (v : PairConfig Q₁ Q₂ → ℝ) :
    pairQuadratic J v ≤
      ∑ p : Fin Q₁ × Fin Q₂,
        J*((p.1.val:ℝ)+p.2.val+2)*((v (plusShift p))^2+(v (minusShift p))^2) := by
  apply Finset.sum_le_sum
  intro p _
  have hw := ladderWeight_le p.1.val p.2.val
  have hw0 : 0 ≤ ladderWeight p.1.val p.2.val := Real.sqrt_nonneg _
  have h₁ := sq_nonneg (v (plusShift p)-v (minusShift p))
  have h₂ : 0 ≤ (v (plusShift p))^2+(v (minusShift p))^2 := by positivity
  calc
    _ ≤ (2*J*ladderWeight p.1.val p.2.val)*((v (plusShift p))^2+(v (minusShift p))^2) := by
      nlinarith [mul_nonneg (mul_nonneg hJ hw0) h₁]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hw (mul_nonneg hJ h₂)
      nlinarith

theorem injection_sum_le {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    (hf : Function.Injective f) (g : β → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∑ i : α, g (f i)) ≤ ∑ i : β, g i := by
  classical
  rw [← Finset.sum_image (f:=g) (g:=f) hf.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hg i)

theorem pair_form_bound {Q₁ Q₂ : ℕ} (U μ J : ℝ) (hJ : 0 ≤ J)
    (v : PairConfig Q₁ Q₂ → ℝ) :
    (∑ p : PairConfig Q₁ Q₂,
       (site U μ p.1.val+site U μ p.2.val-2*J*((p.1.val:ℝ)+p.2.val+2))*(v p)^2) ≤
      pairedForm U μ J v := by
  let g (q : PairConfig Q₁ Q₂) := J*((q.1.val:ℝ)+q.2.val+2)*(v q)^2
  have hg (p) : 0 ≤ g p := by dsimp [g]; positivity
  have hU := injection_sum_le plusShift plusShift_inj g hg
  have hD := injection_sum_le minusShift minusShift_inj g hg
  have hh := pairEdge_bound J hJ v
  have hL (p : Fin Q₁ × Fin Q₂) :
      J*((p.1.val:ℝ)+p.2.val+2)*((v (plusShift p))^2+(v (minusShift p))^2) ≤
        g (plusShift p)+g (minusShift p) := by
    dsimp [g,plusShift,minusShift]
    push_cast
    nlinarith [mul_nonneg hJ (sq_nonneg (v (p.1.succ,p.2.succ)))]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hL p)
  rw [Finset.sum_add_distrib] at h
  unfold pairedForm diagonalEnergy
  have e : (∑ p : PairConfig Q₁ Q₂,
       (site U μ p.1.val+site U μ p.2.val-2*J*((p.1.val:ℝ)+p.2.val+2))*(v p)^2) =
       (∑ p : PairConfig Q₁ Q₂,(site U μ p.1.val+site U μ p.2.val)*(v p)^2) - 2*∑ p, g p := by
    simp only [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    dsimp [g]; ring
  rw [e]
  linarith

end BoseTransfer
