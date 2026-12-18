import LLLQuadratureError
import LLLImageRemainder

open MeasureTheory
namespace LLLCharge
noncomputable section

def centeredWindow (M : ℕ) : Finset ℤ :=
  Finset.Ico (-(M/2 : ℕ) : ℤ) ((M : ℤ) - (M/2 : ℕ))

theorem centeredWindow_card (M : ℕ) : (centeredWindow M).card = M := by
  unfold centeredWindow
  rw [Int.card_Ico]
  omega

theorem centeredWindow_inside {M : ℕ} {a L : ℝ} (ha : 0<a)
    (hML : (M:ℝ)*a=L) {u : ℤ} (hu : u ∈ centeredWindow M) : |a*(u:ℝ)|≤L/2 := by
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hu
  have hA : -(M:ℝ)/2 ≤ (u:ℝ) := by
    have H : -(M:ℤ) ≤ 2*u := by omega
    have HH : -(M:ℝ) ≤ 2*(u:ℝ) := by exact_mod_cast H
    linarith
  have hB : (u:ℝ) ≤ (M:ℝ)/2 := by
    have H : 2*u ≤ (M:ℤ) := by omega
    have HH : 2*(u:ℝ) ≤ (M:ℝ) := by exact_mod_cast H
    linarith
  rw [abs_le]
  constructor
  · have H := mul_le_mul_of_nonneg_left hA ha.le
    nlinarith
  · have H := mul_le_mul_of_nonneg_left hB ha.le
    nlinarith

theorem centeredWindow_outside {M : ℕ} (hM : 3≤M) {a L : ℝ} (ha : 0<a)
    (hML : (M:ℝ)*a=L) {u : ℤ} (hu : u ∉ centeredWindow M) : L/3≤|a*(u:ℝ)| := by
  simp only [centeredWindow,Finset.mem_Ico,not_and_or,not_le,not_lt] at hu
  rw [abs_mul,abs_of_pos ha]
  obtain h|h := hu
  · have H : (M:ℤ)≤ 3*(-u) := by omega
    have E : (M:ℝ)≤3*(-(u:ℝ)) := by exact_mod_cast H
    have J := mul_le_mul_of_nonneg_left E ha.le
    have hneg : (u:ℝ)≤0 := by exact_mod_cast (show u≤0 by omega)
    rw [abs_of_nonpos hneg]
    nlinarith
  · have H : (M:ℤ)≤3*u := by omega
    have E : (M:ℝ)≤3*(u:ℝ) := by exact_mod_cast H
    have J := mul_le_mul_of_nonneg_left E ha.le
    have hpos : 0≤(u:ℝ) := by exact_mod_cast (show 0≤u by omega)
    rw [abs_of_nonneg hpos]
    nlinarith

/-- Bounds the actual missing full-grid part without an assumed sampling
regularity or an approximate grid cutoff. -/
theorem centered_grid_tail {M j l N : ℕ} (hM : 3≤M) (hj : j≤N) (hl : l≤N)
    {a L : ℝ} (ha : 0<a) (hML : (M:ℝ)*a=L) :
    let I := {u : ℤ // u ∉ centeredWindow M}
    Summable (fun u : I => ‖pairFn j l (a*u.val)‖) ∧
    (∑' u : I, ‖pairFn j l (a*u.val)‖) ≤
      (oscEnvelopeConstant N)^2*Real.exp (-oscEnvelopeRate N*L^2/9) *
        imageGridBound (oscEnvelopeRate N*a^2) := by
  intro I
  let C := (oscEnvelopeConstant N)^2*Real.exp (-oscEnvelopeRate N*L^2/9)
  let c := oscEnvelopeRate N
  have hc : 0<c := by dsimp [c,oscEnvelopeRate]; positivity
  have he : 0<c*a^2 := by positivity
  obtain ⟨Hg,Hg'⟩ := alias_explicit_grid_bound he (L := 1) (x := 0) le_rfl (by norm_num)
  have HG : Summable fun u : I => gridTerm (c*a^2) 1 0 u.val := Hg.subtype _
  have hp (u : I) : ‖pairFn j l (a*u.val)‖ ≤ C*gridTerm (c*a^2) 1 0 u.val := by
    have H := pair_derivative_norm_bound (k := 0) (show j+0≤N by simpa) (show l+0≤N by simpa)
      (a*u.val)
    rw [iteratedDeriv_zero] at H
    refine H.trans ?_
    have hlower := centeredWindow_outside hM ha hML u.property
    have Lpos : 0≤L := by rw [← hML]; positivity
    have Hsq : L^2/9≤(a*(u.val:ℝ))^2 := by
      have J := mul_nonneg (show 0≤|a*(u.val:ℝ)|-L/3 by linarith)
        (show 0≤|a*(u.val:ℝ)|+L/3 by positivity)
      rw [← sq_abs (a*(u.val:ℝ))]
      nlinarith
    unfold pairBound C gridTerm
    simp only [pow_zero,one_mul,mul_one,zero_add]
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    dsimp [c] at *
    nlinarith [mul_le_mul_of_nonneg_left Hsq hc.le]
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hp (HG.mul_left C)
  refine ⟨hs, ?_⟩
  have HH := hs.tsum_le_tsum hp (HG.mul_left C)
  rw [tsum_mul_left] at HH
  have Hsub := Summable.tsum_subtype_le (gridTerm (c*a^2) 1 0)
    {u : ℤ | u ∉ centeredWindow M} (fun _ => (Real.exp_pos _).le) Hg
  exact HH.trans (mul_le_mul_of_nonneg_left (Hsub.trans Hg') (by dsimp [C]; positivity))

#print axioms centered_grid_tail
end
end LLLCharge
