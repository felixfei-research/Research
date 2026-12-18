import AABRepairStage
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open scoped BigOperators ENNReal
open Set MeasureTheory

namespace AABRepair

noncomputable def cutFor {n : ℕ} (U : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Finset (Fin n × Fin n) := by
  classical
  exact (S.product Sᶜ).filter (fun uv => U.Adj uv.1 uv.2)

theorem cut_symmetry {n : ℕ} (U : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (cutFor U Sᶜ).card=(cutFor U S).card := by
  classical
  apply le_antisymm
  · apply Finset.card_le_card_of_injOn Prod.swap
    · intro p hp
      have he := Finset.mem_filter.mp hp
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp he.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simpa using h2,h1⟩, U.symm he.2⟩
    · exact Prod.swap_injective.injOn
  · apply Finset.card_le_card_of_injOn Prod.swap
    · intro p hp
      have he := Finset.mem_filter.mp hp
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp he.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2,by simpa using h1⟩, U.symm he.2⟩
    · exact Prod.swap_injective.injOn

theorem cut_as_left {n : ℕ} (U : SimpleGraph (Fin n)) (b : Fin n → Bool) :
    unseenCut U b = cutFor U (leftSide b) := by
  classical
  have h : rightSide b = (leftSide b)ᶜ := by ext v; cases hv : b v <;> simp [leftSide,rightSide,hv]
  simp [unseenCut,cutFor,h]

theorem good_if_small_cuts {n : ℕ} {δ : ℝ} (U : SimpleGraph (Fin n)) (h :
    ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ n/2 →
      δ*S.card*(n-S.card : ℕ)/2 ≤ (cutFor U S).card) :
    goodStart δ U := by
  classical
  intro b
  rw [cut_as_left]
  let S := leftSide b
  have hs : (rightSide b).card = n-S.card := by have hsum : S.card + (rightSide b).card = n := left_right_card b; omega
  change δ*S.card*(rightSide b).card/2 ≤ _
  rw [hs]
  by_cases h0 : S.card=0
  · simp [h0]
  by_cases h1 : S.card≤n/2
  · exact h S (by omega) h1
  have hc : Sᶜ.card = n-S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hN : S.card ≤ n := by simpa using (Finset.card_le_univ S)
  by_cases hf : Sᶜ.card=0
  · have : n-S.card=0 := hc.symm.trans hf
    simp [this]
  have hh := h Sᶜ (by omega) (by omega)
  rwa [cut_symmetry, hc,show n-(n-S.card)=S.card by omega, mul_right_comm δ] at hh

theorem geom_neg_four {n : ℕ} (hn : 2≤n) (k : ℕ) :
    (∑ s ∈ Finset.range k, ((n:ℝ)⁻¹^4)^(s+1)) ≤ 2*(n:ℝ)⁻¹^4 := by
  let x : ℝ := (n:ℝ)⁻¹^4
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hi : (n:ℝ)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) hn'
  have hx : 0≤x := by positivity
  have hx1 : x≤1/2 := by
    exact (pow_le_pow_left₀ (by positivity) hi 4).trans (by norm_num)
  change (∑ s ∈ Finset.range k, x^(s+1)) ≤ 2*x
  simp_rw [show ∀ s, x^(s+1)=x*x^s from fun s => by rw [pow_succ,mul_comm]]
  rw [← Finset.mul_sum]
  rw [mul_comm (2:ℝ) x]
  apply mul_le_mul_of_nonneg_left _ hx
  have hgeom := geom_sum_mul_neg x k
  have : 1/2≤1-x := by linarith
  have hh := mul_le_mul_of_nonneg_left this (show 0≤∑ s ∈ Finset.range k,x^s by positivity)
  have hr : x^k≥0 := by positivity
  linarith only [hh,hgeom,hr]

/-- Cut union for a single stage. The fixed-cut premise is Chernoff for
the independent indicators of genuine unseen edges of that single cut. -/
theorem genuine_stage_bad_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2≤n) (δ : ℝ)
    (U : Ω → SimpleGraph (Fin n))
    (chernoff : ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ n/2 →
      μ.real {ω | (cutFor (U ω) S).card < δ*S.card*(n-S.card : ℕ)/2} ≤
         ((n:ℝ)⁻¹^5)^S.card) :
    μ.real {ω | ¬goodStart δ (U ω)} ≤ 2*(n:ℝ)⁻¹^4 := by
  classical
  let Cut := fun (S : Finset (Fin n)) => {ω | ((cutFor (U ω) S).card:ℝ) < δ*S.card*(n-S.card : ℕ)/2}
  let Family := fun (k : ℕ) => (Finset.univ : Finset (Fin n)).powersetCard (k+1)
  have hsub : {ω | ¬goodStart δ (U ω)} ⊆ ⋃ k ∈ Finset.range (n/2), ⋃ S ∈ Family k, Cut S := by
    intro ω hw
    by_contra h
    apply hw
    apply good_if_small_cuts
    intro S hs hu
    by_contra! hh
    exact h (mem_iUnion.mpr ⟨S.card-1,mem_iUnion.mpr ⟨by simpa using
      (show S.card-1<n/2 by omega),mem_iUnion.mpr ⟨S,mem_iUnion.mpr ⟨
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by omega⟩,hh⟩⟩⟩⟩)
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  calc
    _ ≤ μ.real (⋃ k ∈ Finset.range (n/2), ⋃ S ∈ Family k, Cut S) := measureReal_mono hsub
    _ ≤ ∑ k ∈ Finset.range (n/2), ∑ S ∈ Family k, μ.real (Cut S) := by
      apply (measureReal_biUnion_finset_le _ _).trans
      exact Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range (n/2), ((n:ℝ)⁻¹^4)^(k+1) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k<n/2 := Finset.mem_range.mp hk
      calc
        _ ≤ ∑ _S ∈ Family k, ((n:ℝ)⁻¹^5)^(k+1) := by
          apply Finset.sum_le_sum
          intro S hs
          have hcard := (Finset.mem_powersetCard.mp hs).2
          simpa [Cut,hcard] using chernoff S (by omega) (by omega)
        _ = (n.choose (k+1):ℝ)*((n:ℝ)⁻¹^5)^(k+1) := by
          simp [Family,Finset.card_powersetCard]
        _ ≤ (n:ℝ)^(k+1)*((n:ℝ)⁻¹^5)^(k+1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.choose_le_pow n (k+1)
        _ = _ := by
          rw [← mul_pow]
          congr 1
          field_simp
    _ ≤ _ := geom_neg_four hn _

/-- Multiplicative binomial lower-tail input for a fixed cut is converted to
the simultaneous good-start guarantee. In particular no whole-cut or adaptive
probability bound is supplied to this theorem. -/
theorem genuine_stage_chernoff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2≤n) (δ : ℝ)
    (hδ : 0≤δ) (hscale : 80*Real.log n ≤ δ*n)
    (U : Ω → SimpleGraph (Fin n))
    (chernoff : ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ n/2 →
      μ.real {ω | (cutFor (U ω) S).card < δ*S.card*(n-S.card : ℕ)/2} ≤
         Real.exp (-δ*S.card*(n-S.card : ℕ)/8)) :
    μ.real {ω | ¬goodStart δ (U ω)} ≤ 2*(n:ℝ)⁻¹^4 := by
  apply genuine_stage_bad_probability μ hn δ U
  intro S hS hS'
  refine (chernoff S hS hS').trans ?_
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hnS : (n:ℝ)/2 ≤ (n-S.card:ℕ) := by
    have hh : n ≤ 2*(n-S.card) := by omega
    have hc : (n:ℝ) ≤ 2*(n-S.card:ℕ) := by exact_mod_cast hh
    linarith
  have hmult := mul_le_mul_of_nonneg_left hnS (show 0≤δ*S.card by positivity)
  have hmult' := mul_le_mul_of_nonneg_right hscale (show 0≤(S.card:ℝ) by positivity)
  have he : -δ*(S.card:ℝ)*(n-S.card:ℕ)/8 ≤ -(S.card:ℝ)*(5*Real.log n) := by
    nlinarith only [hmult,hmult']
  refine (Real.exp_le_exp.mpr he).trans_eq ?_
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, show (5:ℝ)*Real.log n = ((5:ℕ):ℝ)*Real.log n by norm_num, Real.exp_nat_mul, Real.exp_log hn',
    ← inv_pow, ← inv_pow]

theorem all_stage_good_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2≤n) (J : ℕ)
    (δ : ℕ → ℝ) (U : ℕ → Ω → SimpleGraph (Fin n))
    (hδ : ∀ j≤J, 0≤δ j)
    (hscale : ∀ j≤J, 80*Real.log n ≤ δ j*n)
    (chernoff : ∀ j≤J, ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ n/2 →
      μ.real {ω | (cutFor (U j ω) S).card < δ j*S.card*(n-S.card : ℕ)/2} ≤
         Real.exp (-δ j*S.card*(n-S.card : ℕ)/8)) :
    μ.real (⋃ j ∈ Finset.range (J+1), {ω | ¬goodStart (δ j) (U j ω)}) ≤
      (J+1)* (2*(n:ℝ)⁻¹^4) := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range (J+1), 2*(n:ℝ)⁻¹^4 := by
      apply Finset.sum_le_sum
      intro j hj
      have hh : j≤J := by have := Finset.mem_range.mp hj; omega
      exact genuine_stage_chernoff μ hn (δ j) (hδ j hh) (hscale j hh) (U j) (chernoff j hh)
    _ = _ := by simp

end AABRepair
