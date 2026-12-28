import ASEPActualReferenceGraphEnergyBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualReferenceQ0_l2 (n:ℕ) (f:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2):
    Summable fun B=>‖actualReferenceQ0 n f B‖^2:=by
  have hfM:homogeneousSqMass n f≠⊤:=by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hf]
    unfold homogeneousSqMass;apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
  have hE:complexExchangeEnergy n f≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hfM) (actualReferenceEnergy_le_mass n f)
  have hfin:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hE) (actualReferenceQ0_bound n f)
  let q:Finset Site→NNReal:=fun B=>‖actualReferenceQ0 n f B‖₊^2
  have hq:Summable q:=ENNReal.tsum_coe_ne_top_iff_summable.mp (by simp_rw [ENNReal.coe_nnreal_eq]; simpa [q] using hfin)
  exact NNReal.summable_coe.mpr hq

def actualReferenceQ0Vec (n:ℕ) (f:FiberPairLp):FiberPairLp:=
  ⟨actualReferenceQ0 n f,memℓp_gen (by
    have hf:Summable fun B:Finset Site=>‖f B‖^2:=by
      simpa using (lp.memℓp f).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
    simpa using actualReferenceQ0_l2 n f hf)⟩

theorem actualReferenceQ0Vec_val (n:ℕ) (f:FiberPairLp) (B:Finset Site):
    actualReferenceQ0Vec n f B=actualReferenceQ0 n f B:=rfl

def actualReferenceQ0Linear (n:ℕ):FiberPairLp→ₗ[ℂ] FiberPairLp where
  toFun:=actualReferenceQ0Vec n
  map_add' f g:=by
    apply Subtype.ext;funext B
    change actualReferenceQ0 n (⇑(f+g)) B= (⇑(actualReferenceQ0Vec n f+actualReferenceQ0Vec n g)) B
    simp only [lp.coeFn_add,Pi.add_apply,actualReferenceQ0Vec_val]
    unfold actualReferenceQ0
    split_ifs
    · rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro e he;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
    · simp
  map_smul' c f:=by
    apply Subtype.ext;funext B
    change actualReferenceQ0 n (⇑(c • f)) B=(⇑(c • actualReferenceQ0Vec n f)) B
    simp only [lp.coeFn_smul,Pi.smul_apply,actualReferenceQ0Vec_val,smul_eq_mul]
    unfold actualReferenceQ0
    split_ifs
    · rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro e he;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
    · simp

theorem actualReferenceQ0Vec_norm (n:ℕ) (f:FiberPairLp):
    ‖actualReferenceQ0Vec n f‖≤(16*(n:ℝ))*‖f‖:=by
  let g:=actualReferenceQ0Vec n f
  have hf:Summable fun B:Finset Site=>‖f B‖^2:=by simpa using (lp.memℓp f).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hg:Summable fun B:Finset Site=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hfN:‖f‖^2=∑' B:Finset Site,‖f B‖^2:=by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) f
  have hgN:‖g‖^2=∑' B:Finset Site,‖g B‖^2:=by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) g
  have hM:homogeneousSqMass n f≤ENNReal.ofReal (‖f‖^2):=by
    rw [hfN,ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hf]
    unfold homogeneousSqMass;apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
  have h:= (actualReferenceQ0_bound n f).trans (mul_le_mul_left' ((actualReferenceEnergy_le_mass n f).trans (mul_le_mul_left' hM _)) (8*n:ℕ))
  change (∑' B:Finset Site,ENNReal.ofReal (‖g B‖^2))≤_ at h
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hg,←hgN] at h
  push_cast at h
  rw [←ENNReal.ofReal_ofNat (n:=8),←ENNReal.ofReal_ofNat (n:=32),←ENNReal.ofReal_natCast (n:=n)] at h
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)] at h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  convert h using 1 <;> ring

def actualReferenceQ0Operator (n:ℕ):FiberPairLp→L[ℂ] FiberPairLp:=
  (actualReferenceQ0Linear n).mkContinuous (16*(n:ℝ)) (actualReferenceQ0Vec_norm n)

#print axioms actualReferenceQ0_l2
#print axioms actualReferenceQ0Operator
end
end ASEPTwoPin
