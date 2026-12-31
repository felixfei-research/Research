import FA1FPinnedWindowEstimate
import Mathlib.Analysis.SpecificLimits.Normed
noncomputable section
open Filter
open scoped BigOperators Topology
namespace FA1FLine

theorem prefixAvg_after_end {X : Type*} [Fintype X] {k j : ℕ} (π : X→ℝ)
    (f : (Fin k→X)→ℝ) (h : k≤j) : prefixAvg π f j=f := by
  have E : tailSites k j=∅ := by ext i;simp [tailSites,not_le.mpr (i.isLt.trans_le h)]
  simp [prefixAvg,E]

theorem prefixDiff_after_end {X : Type*} [Fintype X] {k j : ℕ} (π : X→ℝ)
    (f : (Fin k→X)→ℝ) (h : k≤j) : prefixDiff π f j=0 := by
  unfold prefixDiff
  rw [prefixAvg_after_end π f (by omega),prefixAvg_after_end π f h,sub_self]

theorem bounded_window_overlap (k ℓ : ℕ) (a : ℕ→ℝ)
    (ha : ∀ j,0≤a j) (hzero : ∀ j,k≤j→a j=0) :
    (∑ j∈Finset.range k,∑ i∈Finset.Ico (j+1) (windowEnd k j ℓ),a i) ≤
      (ℓ:ℝ)*(∑ i∈Finset.range k,a i) := by
  calc
    _ ≤ ∑ j∈Finset.range k,∑ i∈Finset.Ico (j+1) (j+ℓ+1),a i := by
      apply Finset.sum_le_sum;intro j _
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (min_le_right _ _)) (fun i _ _=>ha i)
    _ = ∑ j∈Finset.range k,∑ i∈Finset.range ℓ,a (j+1+i) := by
      apply Finset.sum_congr rfl;intro j _
      rw [Finset.sum_Ico_eq_sum_range]
      have E : j+ℓ+1-(j+1)=ℓ := by omega
      rw [E]
    _ = ∑ i∈Finset.range ℓ,∑ j∈Finset.range k,a (j+(1+i)) := by
      rw [Finset.sum_comm]
      simp only [Nat.add_assoc]
    _ ≤ ∑ i∈Finset.range ℓ,∑ j∈Finset.range k,a j := by
      apply Finset.sum_le_sum;intro i _
      rw [←Nat.Ico_zero_eq_range,Finset.sum_Ico_add']
      have H : (Finset.Ico (0+(1+i)) (k+(1+i)))⊆Finset.range (k+(1+i)) := by
        intro j hj;exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      have E : ∑ j∈Finset.range k,a j=∑ j∈Finset.range (k+(1+i)),a j := by
        apply Finset.sum_subset (Finset.range_mono (by omega));intro j _ hj
        exact hzero j (Nat.le_of_not_gt (fun h=>hj (Finset.mem_range.mpr h)))
      exact (Finset.sum_le_sum_of_subset_of_nonneg H (fun j _ _=>ha j)).trans_eq (by rw [Nat.Ico_zero_eq_range,E])
    _ = _ := by simp

theorem pinned_window_global_estimate {k : ℕ} {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (ℓ : ℕ) (f : (Fin k→Bool)→ℝ) :
    ((1-(1-q)^ℓ)^2-2*(1-q)^ℓ*(ℓ:ℝ))*weightedVariance (productWeight (spinWeight q) k) f ≤
      2*∑ j∈Finset.range k,goodWindowEnergy q ℓ j f := by
  let π := spinWeight q
  let d (j : ℕ) := prodNormSq π (prefixDiff π f j)
  let R := (1-q)^ℓ
  have hπ := spinWeight_nonneg hq hQ
  have Hπ := spinWeight_normalized q
  have S := Finset.sum_le_sum (s:=Finset.range k) (fun j hj=>pinned_window_estimate hq hQ ℓ (Finset.mem_range.mp hj) f)
  change (∑ j∈Finset.range k,(1-R)^2*d j) ≤
    ∑ j∈Finset.range k,(2*goodWindowEnergy q ℓ j f+2*R*∑ a∈Finset.Ico (j+1) (windowEnd k j ℓ),d a) at S
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at S
  have M := bounded_window_overlap k ℓ d (fun j=>prodNormSq_nonneg π hπ _)
    (fun j hj=>by simp [d,prefixDiff_after_end π f hj,prodNormSq,weightedMean])
  have HM := mul_le_mul_of_nonneg_left M (show 0≤2*R by exact mul_nonneg (by norm_num) (pow_nonneg (sub_nonneg.mpr hQ) _))
  have V : weightedVariance (productWeight π k) f=∑ j∈Finset.range k,d j :=
    prefixDiff_variance_sum π Hπ f
  change ((1-R)^2-2*R*(ℓ:ℝ))*weightedVariance (productWeight π k) f≤_
  rw [V]
  linarith only [S,HM]

theorem window_length_exists {q : ℝ} (hq : 0<q) (hQ : q<1) :
    ∃ ℓ : ℕ,0<ℓ ∧ (1/2:ℝ)≤(1-(1-q)^ℓ)^2-2*(1-q)^ℓ*(ℓ:ℝ) := by
  let a := 1-q
  have ha : 0≤a := by dsimp [a];linarith
  have ha1 : a<1 := by dsimp [a];linarith
  have A := tendsto_pow_atTop_nhds_zero_of_lt_one ha ha1
  have B := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (show |a|<1 by rwa [abs_of_nonneg ha])
  have H1 : ∀ᶠ n:ℕ in atTop,a^n<(1/16:ℝ) := A.eventually_lt_const (by norm_num)
  have H2 : ∀ᶠ n:ℕ in atTop,(n:ℝ)*a^n<(1/16:ℝ) := by
    simpa using B.eventually_lt_const (show (0:ℝ)<1/16 by norm_num)
  have H3 : ∀ᶠ n:ℕ in atTop,0<n := eventually_gt_atTop 0
  obtain ⟨ℓ,h1,h2,h3⟩ := (H1.and (H2.and H3)).exists
  refine ⟨ℓ,h3,?_⟩
  change (1/2:ℝ)≤(1-a^ℓ)^2-2*a^ℓ*(ℓ:ℝ)
  nlinarith [sq_nonneg (a^ℓ)]

theorem uniform_window_gap {q : ℝ} (hq : 0<q) (hQ : q<1) :
    ∃ ℓ : ℕ,0<ℓ ∧ ∀ k (f : (Fin k→Bool)→ℝ),
      weightedVariance (productWeight (spinWeight q) k) f ≤
        4*∑ j∈Finset.range k,goodWindowEnergy q ℓ j f := by
  obtain ⟨ℓ,hℓ,Hℓ⟩ := window_length_exists hq hQ
  refine ⟨ℓ,hℓ,fun k f=>?_⟩
  have V : 0≤weightedVariance (productWeight (spinWeight q) k) f :=
    Finset.sum_nonneg fun x _=>mul_nonneg (productWeight_nonneg _ (spinWeight_nonneg hq.le hQ.le) k x) (sq_nonneg _)
  have K := mul_le_mul_of_nonneg_right Hℓ V
  have S := pinned_window_global_estimate hq.le hQ.le ℓ f
  linarith only [K,S]

#print axioms pinned_window_global_estimate
#print axioms window_length_exists
#print axioms uniform_window_gap
end FA1FLine
