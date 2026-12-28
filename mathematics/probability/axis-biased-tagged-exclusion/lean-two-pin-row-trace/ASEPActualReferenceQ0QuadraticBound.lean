import ASEPActualReferenceQ0SelfAdjoint
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualReferenceQ0_quadratic_bound (n:ℕ) (f:FiberPairLp):
    ‖actualReferenceQ0Operator n f‖^2≤(16*(n:ℝ))*(inner ℂ f (actualReferenceQ0Operator n f)).re:=by
  let g:=actualReferenceQ0Vec n f
  have hg:Summable fun B:Finset Site=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hgN:‖g‖^2=∑' B:Finset Site,‖g B‖^2:=by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) g
  have h:=actualReferenceQ0_bound n f
  change (∑' B:Finset Site,ENNReal.ofReal (‖g B‖^2))≤_ at h
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hg,←hgN] at h
  have hle:=ENNReal.toReal_mono (show ((8*n:ℕ):ℝ≥0∞)*complexExchangeEnergy n f≠⊤ from ENNReal.mul_ne_top (by finiteness) (by
    have hf:Summable fun B:Finset Site=>‖f B‖^2:=by simpa using (lp.memℓp f).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
    have hfM:homogeneousSqMass n f≠⊤:=by
      apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hf]
      unfold homogeneousSqMass;apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hfM) (actualReferenceEnergy_le_mass n f))) h
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_natCast,←actualReferenceQ0Operator_energy] at hle
  push_cast at hle
  change ‖g‖^2≤_
  convert hle using 1 <;> ring

theorem actualReferenceQ0_complement_bound (n:ℕ) (f:FiberPairLp):
    ‖((16*(n:ℝ):ℝ):ℂ) • f-actualReferenceQ0Operator n f‖≤(16*(n:ℝ))*‖f‖:=by
  have h:=actualReferenceQ0_quadratic_bound n f
  have hp:=actualReferenceQ0Operator_positive n f
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq (𝕜:=ℂ),norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),inner_smul_left]
  rw [Complex.conj_ofReal]
  change (16*(n:ℝ)*‖f‖)^2-2*((((16*(n:ℝ):ℝ):ℂ)*inner ℂ f (actualReferenceQ0Operator n f)).re)+‖actualReferenceQ0Operator n f‖^2≤_
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hm:0≤(16*(n:ℝ))*(inner ℂ f (actualReferenceQ0Operator n f)).re:=mul_nonneg (by positivity) hp
  nlinarith

#print axioms actualReferenceQ0_quadratic_bound
#print axioms actualReferenceQ0_complement_bound
end
end ASEPTwoPin
