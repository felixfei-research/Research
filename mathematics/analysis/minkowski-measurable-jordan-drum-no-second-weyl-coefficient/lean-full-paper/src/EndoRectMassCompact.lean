import EndoDiagonalEnergy
import EndoRealLpFiniteTruncation
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000

theorem endo_neumann_freq_sq {a : ℝ} (ha : 0<a) (n : ℕ) :
    (endoModeFreq a false n)^2 = (Real.pi/a)^2*(n:ℝ)^2 := by
  unfold endoModeFreq endoTrigIndex endoFrequency
  simp only [Bool.false_eq_true,if_false,Int.cast_natCast]
  ring

theorem endo_rect_neumann_tail {a b : ℝ} (ha : 0<a) (hb : 0<b) (M : ℝ) (hM : 0≤M)
    (u : ℕ→endoRectH1 a b) (hu : ∀ n,‖u n‖≤M)
    (ε : ℝ) (hε : 0<ε) :
    ∃ S : Finset (ℕ×ℕ), ∀ n,
      (∑' k,if k∈S then 0 else ‖endoMassCoeff false false (u n) k‖^2) ≤ ε^2 := by
  let c := min ((Real.pi/a)^2) ((Real.pi/b)^2)
  have hc : 0<c := lt_min (sq_pos_of_pos (div_pos Real.pi_pos ha)) (sq_pos_of_pos (div_pos Real.pi_pos hb))
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.sqrt ((M^2+1)/(c*ε^2)))
  have hn : 0<(N:ℝ) := (Real.sqrt_nonneg _).trans_lt hN
  have hq : 0≤(M^2+1)/(c*ε^2) := by positivity
  have HN : M^2 < c*(N:ℝ)^2*ε^2 := by
    have H := (Real.sq_sqrt hq)
    have H' := (sq_lt_sq₀ (Real.sqrt_nonneg _) hn.le).mpr hN
    rw [H] at H'
    have J := (div_lt_iff₀ (show 0<c*ε^2 by positivity)).mp H'
    nlinarith only [J]
  refine ⟨(Finset.range N).product (Finset.range N),?_⟩
  intro n
  let S := (Finset.range N).product (Finset.range N)
  let F : ℕ×ℕ→ℝ := fun k=>endoModeEigenvalue a b false false k*(endoMassCoeff false false (u n) k)^2
  obtain ⟨hF,HF⟩ := endo_diagonal_energy ha hb false false (u n) (by intro h; cases h) (by intro h;cases h)
  have Henergy : (∑' k,F k)≤M^2 := by
    change (∑' k,endoModeEigenvalue a b false false k*(endoMassCoeff false false (u n) k)^2)≤_
    rw [HF]
    have HG := endo_rect_graph_norm_identity a b (u n).val
    have H := pow_le_pow_left₀ (norm_nonneg _) (hu n) 2
    change ‖(u n).val‖^2 ≤ M^2 at H
    nlinarith [sq_nonneg ‖endoRectMassMap a b (u n).val‖,sq_nonneg ‖endoRectTraceMap a b (u n).val‖]
  have hWeight : ∀ k ∉ S, c*(N:ℝ)^2≤endoModeEigenvalue a b false false k := by
    intro k hk
    have hk' : ¬(k.1<N ∧ k.2<N) := by
      intro h
      apply hk
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h.1,Finset.mem_range.mpr h.2⟩
    have Hnot : ¬k.1<N ∨ ¬k.2<N := not_and_or.mp hk'
    unfold endoModeEigenvalue
    rw [endo_neumann_freq_sq ha,endo_neumann_freq_sq hb]
    rcases Hnot with h|h
    · have h1 : (N:ℝ)≤k.1 := by exact_mod_cast Nat.le_of_not_gt h
      have h2 : (N:ℝ)^2≤(k.1:ℝ)^2 := pow_le_pow_left₀ hn.le h1 2
      have h3 : c*(N:ℝ)^2≤(Real.pi/a)^2*(k.1:ℝ)^2 := mul_le_mul (min_le_left _ _) h2 (sq_nonneg _) (sq_nonneg _)
      exact h3.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    · have h1 : (N:ℝ)≤k.2 := by exact_mod_cast Nat.le_of_not_gt h
      have h2 : (N:ℝ)^2≤(k.2:ℝ)^2 := pow_le_pow_left₀ hn.le h1 2
      have h3 : c*(N:ℝ)^2≤(Real.pi/b)^2*(k.2:ℝ)^2 := mul_le_mul (min_le_right _ _) h2 (sq_nonneg _) (sq_nonneg _)
      exact h3.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  let R : ℕ×ℕ→ℝ := fun k=>if k∈S then 0 else ‖endoMassCoeff false false (u n) k‖^2
  have hPos : 0<c*(N:ℝ)^2 := by positivity
  have HD : ∀ k,R k≤(c*(N:ℝ)^2)⁻¹*F k := by
    intro k
    have hFn : 0≤F k := by unfold F endoModeEigenvalue;positivity
    by_cases hk:k∈S
    · change (if k∈S then (0:ℝ) else _) ≤ _
      rw [if_pos hk]
      exact mul_nonneg (inv_nonneg.mpr hPos.le) hFn
    · have H := mul_le_mul_of_nonneg_right (hWeight k hk) (sq_nonneg (endoMassCoeff false false (u n) k))
      simp only [R,hk,if_false,Real.norm_eq_abs,sq_abs]
      rw [←div_eq_inv_mul,le_div_iff₀ hPos]
      simpa [F,mul_comm,mul_left_comm,mul_assoc] using H
  have hDsum : Summable (fun k => (c*(N:ℝ)^2)⁻¹*F k) := hF.mul_left _
  have hR : Summable R := Summable.of_nonneg_of_le (fun k=>by unfold R;split <;> positivity) HD hDsum
  have H := hR.tsum_le_tsum HD hDsum
  rw [tsum_mul_left] at H
  calc
    (∑' k,R k) ≤ (c*(N:ℝ)^2)⁻¹*(∑' k,F k) := H
    _ ≤ (c*(N:ℝ)^2)⁻¹*M^2 := mul_le_mul_of_nonneg_left Henergy (inv_nonneg.mpr hPos.le)
    _ ≤ ε^2 := by rw [←div_eq_inv_mul,div_le_iff₀ hPos];nlinarith only [HN]

theorem endo_rect_mass_subsequence {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (u : ℕ→endoRectH1 a b) (h : ∃ M : ℝ,∀ n,‖u n‖≤M) :
    ∃ v : EndoRectL2 a b,∃ φ : ℕ→ℕ, StrictMono φ ∧
      Tendsto (fun n=>endoRectMassMap a b (u (φ n)).val) atTop (𝓝 v) := by
  obtain ⟨M,hM⟩:=h
  have hM0 : 0≤M := (norm_nonneg _).trans (hM 0)
  let B := endoModeBasis ha hb false false
  let z : ℕ→lp (fun _ : ℕ×ℕ=>ℝ) 2 := fun n=>B.repr (endoRectMassMap a b (u n).val)
  have H (n : ℕ) : ‖z n‖≤M := by
    have HG := endo_rect_graph_norm_identity a b (u n).val
    have H := pow_le_pow_left₀ (norm_nonneg _) (hM n) 2
    change ‖(u n).val‖^2≤M^2 at H
    change ‖B.repr (endoRectMassMap a b (u n).val)‖≤M
    rw [B.repr.norm_map]
    apply le_of_sq_le_sq _ hM0
    nlinarith [sq_nonneg ‖endoRectDxMap a b (u n).val‖,sq_nonneg ‖endoRectDyMap a b (u n).val‖,sq_nonneg ‖endoRectTraceMap a b (u n).val‖]
  have hTail ε hε := endo_rect_neumann_tail ha hb M hM0 u hM ε hε
  obtain ⟨w,φ,hφ,hW⟩ := endo_real_lp_tight_subsequence z M H (fun ε hε=>by
    obtain ⟨S,hS⟩:=hTail ε hε
    refine ⟨S,fun n=>?_⟩
    have E (k : ℕ×ℕ) : z n k = endoMassCoeff false false (u n) k := by
      change B.repr (endoRectMassMap a b (u n).val) k = _
      rw [B.repr_apply_apply,endo_modeBasis_eq]
      rfl
    simp_rw [E]
    exact hS n)
  refine ⟨B.repr.symm w,φ,hφ,?_⟩
  have H := B.repr.symm.continuous.continuousAt.tendsto.comp hW
  simpa [z,Function.comp_def] using H
#print axioms endo_rect_neumann_tail
#print axioms endo_rect_mass_subsequence
end EndoConnected
