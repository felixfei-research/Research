import LLLCoulombClassSummability
import LLLWeightedDetector
namespace LLLCharge
noncomputable section

def classCoulombWeight {M : ℕ} (a : ℝ) (b c : ZMod M) : ℝ :=
  ∑' z : physicalClass M b c, coulombWeight (physicalRadius a (physicalClassIndex z))

theorem midpointCoefficient_norm_radial {r a : ℝ} (hr' : r<1) (q : ℤ × ℤ) :
    ‖midpointCoefficient r a q‖ = gaussianWeight r (physicalRadius a q) := by
  rw [midpointCoefficient_norm hr']
  unfold gaussianWeight physicalRadius gridTerm mehlerAlpha
  rw [Real.sq_sqrt (by positivity),mul_assoc,← Real.exp_add]
  congr 2
  ring

set_option maxHeartbeats 1000000 in
theorem actual_folded_Coulomb_coefficient {r : ℝ} (hr : 0<r) (hr' : r<1) :
    ∃ C : ℝ, ∀ (M : ℕ) [NeZero M] (a L : ℝ),
      0<a → 1≤L → (M:ℝ)*a=L → ∀ b c : ZMod M, (b,c) ≠ 0 →
      ‖foldedDetectorCoefficient r a b c‖^2 ≤
        C/(M:ℝ)^2 * classCoulombWeight a b c := by
  obtain ⟨C,HC⟩ := actual_class_radial_ratio_bound hr hr'
  refine ⟨C,?_⟩
  intro M _ a L ha hL hg b c hbc
  let X := physicalClass M b c
  let f := fun z : X => midpointCoefficient r a (physicalClassIndex z)
  let w := fun z : X => coulombWeight (physicalRadius a (physicalClassIndex z))
  have hinj : Function.Injective (@physicalClassIndex M b c) := by
    intro x y h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hpos (z : X) : 0 < w z := by
    have hz : physicalClassIndex z ≠ 0 := by
      intro H
      have h₁ := congrArg Prod.fst H
      have h₂ := congrArg Prod.snd H
      change z.1.val = 0 at h₁
      change z.2.val = 0 at h₂
      apply hbc
      have hb := z.1.property
      have hc := z.2.property
      rw [h₁,Int.cast_zero] at hb
      rw [h₂,Int.cast_zero] at hc
      exact Prod.ext hb.symm hc.symm
    have Hp := ha.trans_le (physicalRadius_lower ha _ hz)
    unfold w coulombWeight
    exact mul_pos (div_pos (by positivity) Hp) (Real.exp_pos _)
  have hf : Summable f := (Summable.of_norm (midpointCoefficient_summable hr hr' ha)).comp_injective hinj
  have hw : Summable w := (coulomb_lattice_summability ha).comp_injective hinj
  obtain ⟨HS,HB⟩ := HC M b c a L ha hL hg
  have E : ∀ z, ‖f z‖ = gaussianWeight r (physicalRadius a (physicalClassIndex z)) :=
    fun z => midpointCoefficient_norm_radial hr' _
  have h1 := weighted_mode_tsum_sq w f (fun _ => 1) hpos
    (by simp only [E]; exact HS) (by simpa using hw) (by simpa using hf)
  simp only [mul_one,norm_one,one_pow] at h1
  simp_rw [E] at h1
  have hb' := h1.trans (mul_le_mul_of_nonneg_right HB (tsum_nonneg (fun z => (hpos z).le)))
  have hsum : (∑' z, f z) = ∑' k : intResidueFiber M c, ∑' j : intResidueFiber M b,
      midpointCoefficient r a (j.val,k.val) := by
    let G (j : intResidueFiber M b) (k : intResidueFiber M c) :=
      midpointCoefficient r a (j.val,k.val)
    have HG : Summable (Function.uncurry G) := hf
    have Hswap : Summable (fun z : intResidueFiber M c × intResidueFiber M b =>
      G z.2 z.1) := HG.prod_symm
    exact ((Equiv.prodComm (intResidueFiber M c) (intResidueFiber M b)).tsum_eq f).symm.trans Hswap.tsum_prod
  unfold foldedDetectorCoefficient classCoulombWeight
  rw [← hsum,norm_mul,mul_pow,norm_div,norm_one,Complex.norm_natCast,div_pow,one_pow]
  change 1 * ((M:ℝ)^2)⁻¹ * ‖∑' z, f z‖ ^ 2 ≤ C / (M:ℝ)^2 * (∑' z, w z)
  rw [one_mul]
  calc
    _ ≤ ((M:ℝ)^2)⁻¹ * (C * ∑' z, w z) := mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = _ := by ring

#print axioms actual_folded_Coulomb_coefficient
end
end LLLCharge
