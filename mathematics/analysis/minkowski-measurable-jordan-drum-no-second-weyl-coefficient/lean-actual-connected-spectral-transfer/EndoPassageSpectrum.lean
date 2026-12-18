import EndoAxisModes
import EndoPassageTiles
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Set MeasureTheory EndoSpray EndoJordan Filter
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected

theorem actual_passSide_pos (D : ℝ) (q : ℕ) (k : PassageId q) : 0<passSide D q k := by
  rcases k with ⟨n,(h|v|u)⟩
  · exact gap_pos D q n
  · exact gap_pos D q n
  · exact mul_pos (radius_pos _ _ _) (Real.exp_pos _)

theorem actual_passSides_summable {D : ℝ} (hD : 0<D) (q : ℕ) :
    Summable (passSide D q) := by
  refine (summable_sigma_of_nonneg (passSide_nonneg D q)).mpr ⟨fun n=>(hasSum_fintype (fun i : PassageAtBlock q n=>passSide D q ⟨n,i⟩)).summable,?_⟩
  refine ((tileGapBudget_summable hD q).mul_left 4).of_nonneg_of_le
    (fun n=>tsum_nonneg fun i=>passSide_nonneg D q ⟨n,i⟩) ?_
  intro n
  rw [tsum_fintype]
  calc
    ∑ i : PassageAtBlock q n, passSide D q ⟨n,i⟩ ≤ ∑ _ : PassageAtBlock q n, tileGapBudget D q n :=
      Finset.sum_le_sum fun i _=>passSide_le_budget D q ⟨n,i⟩
    _ = (Fintype.card (PassageAtBlock q n):ℝ)*tileGapBudget D q n := by simp [nsmul_eq_mul]
    _ ≤ 4*((rows q n : ℝ)^2*tileGapBudget D q n) := by
      have h : (Fintype.card (PassageAtBlock q n):ℝ)≤4*(rows q n:ℝ)^2 := by exact_mod_cast passage_count_le q n
      nlinarith [mul_le_mul_of_nonneg_right h (tileGapBudget_nonneg D q n)]

def passageDCount (d en : ℝ) : ℝ := rectCount (Real.pi/d) (Real.pi/d) en
def passageMCount (d en : ℝ) : ℝ := (windowSquareModes (Real.pi/d) en).card
def passageAreaTerm (d en : ℝ) : ℝ := d^2*en/(4*Real.pi)

theorem passage_square_error (d en : ℝ) (hd : 0<d) (he : 0≤en) :
    ‖passageDCount d en-passageAreaTerm d en‖≤(2/Real.pi)*d*Real.sqrt en ∧
    ‖passageMCount d en-passageAreaTerm d en‖≤(3/Real.pi)*d*Real.sqrt en := by
  let a := Real.pi/d
  have hA : 0<a := div_pos Real.pi_pos hd
  have hArea : Real.pi*en/(4*a*a)=passageAreaTerm d en := by
    unfold passageAreaTerm a
    field_simp [Real.pi_pos.ne', hd.ne']
  have hL := actual_rect_remainder hA hA he
  rw [hArea] at hL
  have hS : Real.sqrt en / a = d*Real.sqrt en/Real.pi := by
    simp [a,div_div_eq_mul_div,mul_comm]
  have hD : ‖passageDCount d en-passageAreaTerm d en‖≤(2/Real.pi)*d*Real.sqrt en := by
    rw [Real.norm_eq_abs,abs_of_nonpos (show passageDCount d en-passageAreaTerm d en≤0 from by
      dsimp [passageDCount,a] at hL ⊢
      linarith [hL.1])]
    change _ ≤ _
    have hg := hL.2
    rw [hS] at hg
    change _ - passageDCount d en ≤ _ at hg
    rw [show -(passageDCount d en-passageAreaTerm d en)=passageAreaTerm d en-passageDCount d en by ring]
    exact hg.trans_eq (by ring)
  refine ⟨hD,?_⟩
  rw [passageMCount,window_card,Nat.cast_add,show (rectCount a a en:ℝ)=passageDCount d en by rfl,
    add_sub_right_comm]
  have hFloor := Nat.floor_le (div_nonneg (Real.sqrt_nonneg en) hA.le)
  have hFl : (⌊Real.sqrt en/a⌋₊:ℝ)≤d*Real.sqrt en/Real.pi := hFloor.trans_eq hS
  have hNorm : ‖(⌊Real.sqrt en/a⌋₊:ℝ)‖=⌊Real.sqrt en/a⌋₊ := Real.norm_of_nonneg (Nat.cast_nonneg _)
  exact (norm_add_le _ _).trans (by rw [hNorm]; exact (add_le_add hD hFl).trans_eq (by ring))

def passageTotalArea (D : ℝ) (q : ℕ) : ℝ := ∑' k : PassageId q,(passSide D q k)^2

theorem passage_error_sum (D : ℝ) (hD : 0<D) (q : ℕ) (en : ℝ) (he : 0≤en)
    (isMixed : Bool) :
    let F := if isMixed then passageMCount else passageDCount
    Summable (fun k : PassageId q => F (passSide D q k) en) ∧
    ‖(∑' k : PassageId q,F (passSide D q k) en)-passageTotalArea D q*en/(4*Real.pi)‖ ≤
      ((3/Real.pi)*Real.sqrt en)*(∑' k : PassageId q,passSide D q k) := by
  let F := if isMixed then passageMCount else passageDCount
  let S := passSide D q
  let K := (3/Real.pi)*Real.sqrt en
  let diff := fun k => F (S k) en-passageAreaTerm (S k) en
  have hS := actual_passSides_summable hD q
  have h0 : ∀ k,0≤S k := passSide_nonneg D q
  have hsB (k : PassageId q) : ‖diff k‖≤K*S k := by
    have h := passage_square_error (S k) en (actual_passSide_pos D q k) he
    cases isMixed
    · refine h.1.trans ?_
      dsimp [K]
      have hAdd : 0≤(1/Real.pi)*S k*Real.sqrt en :=
        mul_nonneg (mul_nonneg (div_nonneg zero_le_one Real.pi_pos.le) (h0 k)) (Real.sqrt_nonneg en)
      calc
        _ ≤ (2/Real.pi)*S k*Real.sqrt en+(1/Real.pi)*S k*Real.sqrt en := le_add_of_nonneg_right hAdd
        _ = _ := by ring
    · exact h.2.trans_eq (by dsimp [K]; ring)
  have hDiffNorm : Summable (fun k=>‖diff k‖) := (hS.mul_left K).of_nonneg_of_le
    (fun _=>norm_nonneg _) hsB
  have hDiff := hDiffNorm.of_norm
  have hSq : Summable (fun k=> (S k)^2) := by
    refine (hS.mul_left (∑' k,S k)).of_nonneg_of_le (fun k=>sq_nonneg _) ?_
    intro k
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hS.le_tsum k (fun j _=>h0 j)) (h0 k)
  have hArea : Summable (fun k=>passageAreaTerm (S k) en) := by
    simpa [passageAreaTerm,mul_div_assoc] using hSq.mul_right (en/(4*Real.pi))
  have hCount : Summable (fun k=>F (S k) en) := by
    simpa only [diff,sub_add_cancel] using hDiff.add hArea
  change Summable _ ∧ ‖_‖≤_
  refine ⟨hCount,?_⟩
  have heq : (∑' k : PassageId q,passageAreaTerm (S k) en)=passageTotalArea D q*en/(4*Real.pi) := by
    simp only [passageAreaTerm,tsum_div_const,tsum_mul_right,passageTotalArea,S]
  rw [←heq,←hCount.tsum_sub hArea]
  exact (norm_tsum_le_tsum_norm hDiffNorm).trans
    ((hDiffNorm.tsum_le_tsum hsB (hS.mul_left K)).trans_eq tsum_mul_left)

#print axioms actual_passSides_summable
#print axioms passage_error_sum
end EndoConnected
