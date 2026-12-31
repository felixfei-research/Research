import FA1FPinnedLocalPathBound
import FA1FPinnedWindowGap
noncomputable section
open scoped BigOperators
namespace FA1FLine

theorem coordDifference_bool_sq_le {k : ℕ} {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (i : Fin k) (f : (Fin k→Bool)→ℝ) (x : Fin k→Bool) :
    (f x-coordAvg (spinWeight q) i f x)^2≤(f (toggle i x)-f x)^2 := by
  have E : f x-coordAvg (spinWeight q) i f x =
      spinWeight q (!x i)*(f x-f (toggle i x)) := by
    unfold coordAvg toggle
    rw [Fintype.sum_bool]
    cases h:x i
    · have H : Function.update x i false=x := by rw [←h,Function.update_eq_self]
      simp [H,h,spinWeight];ring
    · have H : Function.update x i true=x := by rw [←h,Function.update_eq_self]
      simp [H,h,spinWeight];ring
  rw [E,mul_pow]
  have H : (spinWeight q (!x i))^2≤1 :=
    pow_le_one₀ (spinWeight_nonneg hq hQ _) (by cases h:(!x i) <;> simp [spinWeight,h,hq,hQ])
  rw [show (f (toggle i x)-f x)^2=(f x-f (toggle i x))^2 by ring]
  exact (mul_le_mul_of_nonneg_right H (sq_nonneg _)).trans_eq (one_mul _)

theorem goodWindow_pointwise_edge_bound {k j ℓ : ℕ} {q : ℝ} (hq : 0<q) (hQ : q<1)
    (hj : j<k) (hℓ : 0<ℓ) (f : (Fin k→Bool)→ℝ) (x : Fin k→Bool) :
    ((1-windowBad k j ℓ x)*(f x-coordAvg (spinWeight q) ⟨j,hj⟩ f x))^2 ≤
      (2*(ℓ:ℝ)+1)^2*localPinnedEnergy q j ℓ f x := by
  rcases windowBad_indicator k j ℓ x with E|E
  · rw [E,sub_zero,one_mul]
    have H := goodWindow_flip_abs_bound hq hQ hj hℓ f x E
    have K := pow_le_pow_left₀ (abs_nonneg _) H 2
    rw [sq_abs,mul_pow,Real.sq_sqrt (localPinnedEnergy_nonneg hq hQ j ℓ f x)] at K
    exact (coordDifference_bool_sq_le hq.le hQ.le ⟨j,hj⟩ f x).trans K
  · rw [E,sub_self,zero_mul,zero_pow (by norm_num : (2:ℕ)≠0)]
    exact mul_nonneg (sq_nonneg _) (localPinnedEnergy_nonneg hq hQ j ℓ f x)

def pinnedEdgeMean {k : ℕ} (q : ℝ) (f : (Fin k→Bool)→ℝ) (i : Fin k) : ℝ :=
  weightedMean (productWeight (spinWeight q) k) (pinnedRightEdge f i)

theorem pinnedEdgeMean_nonneg {k : ℕ} {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (f : (Fin k→Bool)→ℝ) (i : Fin k) : 0≤pinnedEdgeMean q f i :=
  Finset.sum_nonneg fun x _=>mul_nonneg (productWeight_nonneg _ (spinWeight_nonneg hq hQ) _ x)
    (pinnedRightEdge_nonneg f i x)

theorem localPinnedEnergy_mean {k : ℕ} (q : ℝ) (j ℓ : ℕ) (f : (Fin k→Bool)→ℝ) :
    weightedMean (productWeight (spinWeight q) k) (localPinnedEnergy q j ℓ f) =
      (pinMinWeight q^ℓ)⁻¹*∑ i∈localSites k j ℓ,pinnedEdgeMean q f i := by
  unfold localPinnedEnergy pinnedEdgeMean
  change (∑ x,productWeight (spinWeight q) k x*((pinMinWeight q^ℓ)⁻¹*
    ∑ i∈localSites k j ℓ,avgOn (spinWeight q) (localSites k j ℓ) (pinnedRightEdge f i) x))=_
  calc
    _ = (pinMinWeight q^ℓ)⁻¹*(∑ x,∑ i∈localSites k j ℓ,
      productWeight (spinWeight q) k x*avgOn (spinWeight q) (localSites k j ℓ) (pinnedRightEdge f i) x) := by
        simp_rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro x _
        apply Finset.sum_congr rfl;intro i _;ring
    _ = _ := by
      rw [Finset.sum_comm];congr 1;apply Finset.sum_congr rfl;intro i _
      exact avgOn_mean_invariant _ (spinWeight_normalized q) _ _

theorem goodWindowEnergy_edge_mean_bound {k j ℓ : ℕ} {q : ℝ} (hq : 0<q) (hQ : q<1)
    (hj : j<k) (hℓ : 0<ℓ) (f : (Fin k→Bool)→ℝ) :
    goodWindowEnergy q ℓ j f ≤
      (2*(ℓ:ℝ)+1)^2*(pinMinWeight q^ℓ)⁻¹*∑ i∈localSites k j ℓ,pinnedEdgeMean q f i := by
  unfold goodWindowEnergy
  rw [dif_pos hj]
  calc
    _ ≤ (2*(ℓ:ℝ)+1)^2*weightedMean (productWeight (spinWeight q) k) (localPinnedEnergy q j ℓ f) := by
      unfold prodNormSq weightedMean
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      have H := mul_le_mul_of_nonneg_left (goodWindow_pointwise_edge_bound hq hQ hj hℓ f x)
        (productWeight_nonneg _ (spinWeight_nonneg hq.le hQ.le) k x)
      convert H using 1 <;> ring
    _ = _ := by rw [localPinnedEnergy_mean];ring

#print axioms coordDifference_bool_sq_le
#print axioms goodWindowEnergy_edge_mean_bound
end FA1FLine
