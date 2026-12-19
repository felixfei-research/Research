import LondonBoundedPartition
open Set Filter Finset Metric
open scoped BigOperators Topology
namespace LondonUniform
noncomputable section
variable {I : Type*} [LinearOrder I]

def partnerWeight {C : Type*} [DecidableEq C] (F : Finset I) (x : I→E3) (G:I→C) (i:I) :=
  ∑ j∈F.erase i,if G i=G j then wPair x 6 (i,j) else 0

theorem all_separated_inverse_rows
    (F : Finset I) (x : I→E3) (R : ℝ) (hR : 0<R)
    (hSep : ∀ i∈F,∀ j∈F,i≠j → R≤dist (x i) (x j))
    {k : ℕ} (hk : 4≤k) (i : I) (hi : i∈F) :
    (∑ j∈F.erase i,wPair x k (i,j))≤250/R^k := by
  have h := shell_tail_row_sum (F.erase i) x (x i) R R hR le_rfl hk
    (fun j hj l hl hjl => hSep j (mem_erase.1 hj).2 l (mem_erase.1 hl).2 hjl)
    (fun j hj => hSep j (mem_erase.1 hj).2 i hi (mem_erase.1 hj).1)
  have he : (∑ j∈F.erase i,wPair x k (i,j)) = ∑ j∈F.erase i,((dist (x j) (x i))^k)⁻¹ := by
    exact sum_congr rfl fun _ _ => by unfold wPair; rw [dist_comm]
  rw [he]
  simpa [hR.ne'] using h

theorem partner_weight_row_and_total {C : Type*} [DecidableEq C]
    (F : Finset I) (x : I→E3) (G:I→C) (R : ℝ) (hR : 0<R)
    (hSep : ∀ i∈F,∀ j∈F,i≠j → R≤dist (x i) (x j)) :
    (∀ i,0≤partnerWeight F x G i) ∧
    (∀ i∈F,partnerWeight F x G i≤250/R^6) ∧
    (∑ i∈F,partnerWeight F x G i)≤2*W6 F x := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro i
    exact sum_nonneg fun j _=>ite_nonneg (inv_nonneg.2 (pow_nonneg dist_nonneg _)) le_rfl
  · intro i hi
    apply le_trans _ (all_separated_inverse_rows F x R hR hSep (k:=6) (by decide) i hi)
    apply sum_le_sum
    intro j _
    split
    · exact le_rfl
    · unfold wPair; positivity
  · rw [← double_pair_weight F x]
    apply sum_le_sum
    intro i hi
    unfold partnerWeight
    calc
      _ ≤ ∑ j∈F.erase i,wPair x 6 (i,j) := by
        apply sum_le_sum
        intro j _
        split
        · exact le_rfl
        · unfold wPair; positivity
      _ ≤ ∑ j∈F,wPair x 6 (i,j) :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by unfold wPair; positivity)

theorem cross_group_error_uniform_row_sum {C : Type*} [DecidableEq C]
    (F : Finset I) (x : I→E3) (G:I→C) (R : ℝ) (hR : 0<R)
    (hSep : ∀ i∈F,∀ j∈F,i≠j → R≤dist (x i) (x j)) :
    (∑ e∈(edges F).filter (fun e => G e.1≠G e.2),
        wPair x 5 e * partnerWeight F x G e.1 * partnerWeight F x G e.2)
       ≤ (125000 / R^11)* W6 F x := by
  let a := partnerWeight F x G
  have hA := partner_weight_row_and_total F x G R hR hSep
  let P := (F.product F).filter (fun e : I×I => e.1≠e.2)
  let f (e : I×I) := wPair x 5 e * a e.1 * a e.2
  have hN e : 0≤f e := mul_nonneg (mul_nonneg (inv_nonneg.2 (pow_nonneg dist_nonneg _)) (hA.1 _)) (hA.1 _)
  have hSub : (edges F).filter (fun e=>G e.1≠G e.2) ⊆ P := by
    intro e he
    have h := mem_filter.1 (mem_filter.1 he).1
    exact mem_filter.2 ⟨h.1,h.2.ne⟩
  have hRow i (hi : i∈F) :
      (∑ j∈F.erase i,f (i,j)) ≤ (250^2/R^11)*a i := by
    calc
      _ ≤ ∑ j∈F.erase i,(250/R^6)*a i*wPair x 5 (i,j) := by
        apply sum_le_sum
        intro j hj
        unfold f
        rw [show wPair x 5 (i,j)*a i*a j = a j*(a i*wPair x 5 (i,j)) by ring,
          mul_assoc]
        exact mul_le_mul_of_nonneg_right (hA.2.1 j (mem_erase.1 hj).2)
          (mul_nonneg (hA.1 i) (inv_nonneg.2 (pow_nonneg dist_nonneg _)))
      _ = (250/R^6)*a i*(∑ j∈F.erase i,wPair x 5 (i,j)) := (mul_sum ..).symm
      _ ≤ (250/R^6)*a i*(250/R^5) := mul_le_mul_of_nonneg_left
        (all_separated_inverse_rows F x R hR hSep (k:=5) (by decide) i hi)
        (mul_nonneg (by positivity) (hA.1 i))
      _ = _ := by field_simp
  have hP : ∑ e∈P,f e = ∑ i∈F,∑ j∈F.erase i,f (i,j) := by
    unfold P
    rw [sum_filter]
    change (∑ e∈F ×ˢ F,if e.1≠e.2 then f e else 0) = _
    rw [sum_product]
    apply sum_congr rfl
    intro i hi
    rw [← filter_ne']
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    simp only [ne_comm]
  change (∑ e∈(edges F).filter (fun e=>G e.1≠G e.2), f e) ≤ _
  calc
    _ ≤ ∑ e∈P,f e := sum_le_sum_of_subset_of_nonneg hSub (fun e _ _=>hN e)
    _ = ∑ i∈F,∑ j∈F.erase i,f (i,j) := hP
    _ ≤ ∑ i∈F,(250^2/R^11)*a i := sum_le_sum hRow
    _ = (250^2/R^11)*(∑ i∈F,a i) := (mul_sum ..).symm
    _ ≤ (250^2/R^11)*(2*W6 F x) := mul_le_mul_of_nonneg_left hA.2.2 (by positivity)
    _ = _ := by ring

theorem atomic_cutoff_error_is_relative
    (c C ε : ℝ) (hc : 0<c) (hC : 0≤C) (hε : 0<ε) :
    ∃ R₀>0,∀ (F : Finset I) (x : I→E3) (s : I→ℝ),
      (∀ i∈F,R₀≤s i) → (∑ i∈F,((s i)^6)⁻¹)≤2*W6 F x →
      (∑ i∈F,C*Real.exp (-c*s i))≤ε*W6 F x := by
  have hscale : Tendsto (fun s : ℝ => c*s) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp hscale
  have hlim : Tendsto (fun s : ℝ => s^6*Real.exp (-c*s)) atTop (𝓝 0) := by
    have hh := h0.mul_const ((c^6)⁻¹)
    convert hh using 1
    · ext s
      simp only [Function.comp_apply, mul_pow, ← mul_assoc]
      field_simp
    · simp
  have hE : ∀ᶠ s : ℝ in atTop, C*(s^6*Real.exp (-c*s)) < ε/2 := by
    have h : Tendsto (fun s => C*(s^6*Real.exp (-c*s))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x:=C)).mul hlim
    exact h.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity))
  obtain ⟨R₁,h₁⟩ := eventually_atTop.1 hE
  refine ⟨max R₁ 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro F x s hs hsum
  calc
    _ ≤ ∑ i∈F,(ε/2)*((s i)^6)⁻¹ := by
      apply sum_le_sum
      intro i hi
      have hsi : 0<s i := zero_lt_one.trans_le ((le_max_right _ _).trans (hs i hi))
      have hh := (h₁ (s i) ((le_max_left _ _).trans (hs i hi))).le
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      convert hh using 1 <;> ring
    _ = (ε/2)*(∑ i∈F,((s i)^6)⁻¹) := (mul_sum ..).symm
    _ ≤ (ε/2)*(2*W6 F x) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

#print axioms cross_group_error_uniform_row_sum
#print axioms atomic_cutoff_error_is_relative
end
end LondonUniform
