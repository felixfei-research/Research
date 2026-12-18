import NashKernelTranslation
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

/-- The boundary offsets have weight at most twice the fixed margin over the box length. -/
lemma bulk_average_error {u : ℕ→ℝ} {C ε : ℝ} {n d : ℕ} (hn : 0<n)
    (hd : 2*d≤n) (hε : 0≤ε)
    (hu : ∀ t, |u t|≤C)
    (hg : ∀ t, d≤t → t<n-d → |u t|≤ε) :
    |(n:ℝ)⁻¹*(∑ t ∈ Finset.range n,u t)| ≤ ε+2*(d:ℝ)*C*(n:ℝ)⁻¹ := by
  let G := Finset.Ico d (n-d)
  let R := Finset.range n
  let B := R \ G
  have hG : G⊆R := fun t ht=>Finset.mem_range.mpr ((Finset.mem_Ico.mp ht).2.trans_le (Nat.sub_le ..))
  have Ec : B.card=2*d := by
    rw [Finset.card_sdiff_of_subset hG,Finset.card_range]
    simp [G,Nat.card_Ico]
    omega
  have E : ∑ t ∈ G,|u t| + ∑ t ∈ B,|u t| = ∑ t ∈ R,|u t| := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff : Disjoint G B),show G∪B=R from Finset.union_sdiff_of_subset hG]
  have F : ∑ t ∈ G,|u t| ≤ (n:ℝ)*ε := by
    calc
      _ ≤ ∑ t ∈ G, ε := Finset.sum_le_sum fun t ht=>hg _ (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2
      _ = (G.card:ℝ)*ε := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hG).trans_eq (Finset.card_range n)) hε
  have H : ∑ t ∈ B,|u t| ≤ 2*(d:ℝ)*C := by
    calc
      _ ≤ ∑ t ∈ B,C := Finset.sum_le_sum fun t _=>hu t
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Ec]; push_cast; ring
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)⁻¹)]
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (by positivity)).trans
  rw [← E]
  apply (mul_le_mul_of_nonneg_left (add_le_add F H) (by positivity)).trans_eq
  have hh : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end NishimoriCoexistence
