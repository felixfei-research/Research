import GibbsDetectorEnd
open scoped BigOperators
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "A" => Block k → ℝ
noncomputable def bond (r : Fin (k+1)) (b : Block k) : ℝ :=
  -(GibbsFlip.spin (b 0) * GibbsFlip.spin (b r))
theorem bond_short (r : Fin (k+1)) : ShortBlock r.val (bond r) := by
  intro x y h
  unfold bond
  rw [h 0 (by simp),h r le_rfl]
theorem shortBlock_mono {R r : ℕ} (h : R≤r) {f : A}
    (hf : ShortBlock R f) : ShortBlock r f := by
  intro x y hx
  exact hf x y (fun i hi => hx i (hi.trans h))

noncomputable def stageResidual (W Aminus : A) (r : Fin (k+1)) (θ a M : ℝ) : A :=
  W+θ • (bond r+(16*M/a) • wholeWordPenalty) - (Aminus+a • bond r)

theorem exact_stage_coeff_bound (W Aminus : A) (r : Fin (k+1)) (θ a M : ℝ)
    (hr : 2*(r.val:ℤ)+1 < ((k+1:ℕ):ℤ))
    (hW : ShortBlock r.val W) (hA : ShortBlock r.val Aminus)
    (ha : 0 < a) (hM : 0 < M)
    (hQ : quotientNorm (blockInteraction (stageResidual W Aminus r θ a M)) ≤ 2*M) :
    |16*M*θ/a| ≤ 8*M ∧ |θ| ≤ a/2 := by
  let D (f : A) := GibbsFlip.detect (r.val:ℤ) (localBlockEnergy f)
  have hadd (f g : A) : D (f+g)=D f+D g := by
    unfold D GibbsFlip.detect GibbsFlip.cost localBlockEnergy
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    ring
  have hsub (f g : A) : D (f-g)=D f-D g := by
    unfold D GibbsFlip.detect GibbsFlip.cost localBlockEnergy
    simp only [Pi.sub_apply,Finset.sum_sub_distrib]
    ring
  have hmul (a : ℝ) (f : A) : D (a • f)=a*D f := by
    unfold D GibbsFlip.detect GibbsFlip.cost localBlockEnergy
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    ring
  have hD : D (stageResidual W Aminus r θ a M) = 16*M*θ/a := by
    unfold stageResidual
    rw [hsub,hadd,hadd,hmul,hadd,hmul,hmul]
    dsimp only [D]
    rw [detector_shortBlock _ _ hW,
      detector_shortBlock _ _ hA,detector_shortBlock _ _ (bond_short r),
      detector_word_eq_one _ (by positivity) hr]
    ring
  have hh := localBlock_detector_quotient (stageResidual W Aminus r θ a M) (r.val:ℤ)
  change |D (stageResidual W Aminus r θ a M)| ≤ _ at hh
  rw [hD] at hh
  have ht : |16*M*θ/a| ≤ 8*M := by linarith
  refine ⟨ht,?_⟩
  rw [abs_div,abs_mul,abs_of_nonneg (show 0 ≤ 16*M by positivity),abs_of_pos ha,
    div_le_iff₀ ha] at ht
  by_contra! hh'
  have h₁ := mul_pos hM (sub_pos.mpr hh')
  nlinarith only [ht,h₁]
#print axioms exact_stage_coeff_bound
end GibbsFit.Binary
