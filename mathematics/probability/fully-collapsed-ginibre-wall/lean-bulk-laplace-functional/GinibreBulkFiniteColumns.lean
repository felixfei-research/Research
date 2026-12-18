import GinibreBulkKernelFormula
import GinibreGramBridge

open MeasureTheory Filter Set Matrix Polynomial
open scoped SchwartzMap ENNReal InnerProductSpace ComplexConjugate Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 120000

def bulkFiniteEmbedding (n : ℕ) (y₀ : ℝ) : (Fin (n+1) → ℂ) →ₗ[ℂ] BulkL2 where
  toFun c := ∑ i : Fin (n+1), c i • bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀ i.val
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,smul_smul]

lemma bulkFiniteEmbedding_coeff (n : ℕ) (y₀ : ℝ) (c : Fin (n+1) → ℂ) (j : ℕ) :
    bulkBN n y₀ (bulkFiniteEmbedding n y₀ c) j =
      if h : j < n+1 then c ⟨j,h⟩ else 0 := by
  change bulkBN n y₀ (∑ i : Fin (n+1), _) j = _
  simp only [map_sum,map_smul,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    bulkPhysicalBasis_coeff_self,mul_ite,mul_one,mul_zero]
  split
  next h =>
    have hf (i : Fin (n+1)) : j=i.val ↔ (⟨j,h⟩:Fin (n+1)) = i := ⟨fun h => Fin.ext h,fun hi => congrArg Fin.val hi⟩
    simp_rw [hf]
    rw [Finset.sum_ite_eq]
    simp
  next h =>
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro hi
    exact h (hi ▸ i.isLt)

lemma bulkFiniteLower_embedding (n : ℕ) (y₀ : ℝ) (c : Fin (n+1) → ℂ) :
    bulkFiniteLower (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) (bulkFiniteEmbedding n y₀ c) =
      bulkFiniteEmbedding n y₀ ((shift (n+1)).mulVec c) := by
  let N := bulkN n
  let b := bulkPhysicalBasis N (bulkN_pos n) y₀
  apply b.repr.injective
  ext j
  change bulkBN n y₀ _ j = bulkBN n y₀ _ j
  rw [bulkFiniteEmbedding_coeff]
  unfold bulkBN
  rw [bulkFiniteLower_coeff]
  change (if bulkOscEigen N (j+1) < 2 then
    (bulkWeightDown N j:ℂ) * bulkBN n y₀ (bulkFiniteEmbedding n y₀ c) (j+1) else 0) = _
  rw [bulkFiniteEmbedding_coeff]
  by_cases hj : j+1 < n+1
  · have hj' : j < n+1 := by omega
    have hE : bulkOscEigen N (j+1) < 2 := by
      unfold bulkOscEigen N bulkN
      rw [div_lt_iff₀ (by positivity)]
      push_cast
      have hz : (j:ℝ)+1 ≤ n := by exact_mod_cast Nat.le_of_lt_succ hj
      linarith
    rw [if_pos hE, dif_pos hj, dif_pos hj']
    unfold Matrix.mulVec dotProduct shift
    simp only [Fin.val_mk, mul_ite, zero_mul]
    have hx (i : Fin (n+1)) : i.val = j+1 ↔ i = (⟨j+1,hj⟩:Fin (n+1)) := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    simp_rw [hx,ite_mul,zero_mul]
    rw [Finset.sum_ite_eq']
    simp [bulkWeightDown,N,bulkN]
  · have hz : (if bulkOscEigen N (j+1) < 2 then
        (bulkWeightDown N j:ℂ) * (if h : j+1 < n+1 then c ⟨j+1,h⟩ else 0) else 0) = 0 := by
      simp [hj]
    rw [hz]
    split
    next h =>
      symm
      unfold Matrix.mulVec dotProduct shift
      apply Finset.sum_eq_zero
      intro i _
      have hne : i.val ≠ j+1 := fun hi => hj (hi ▸ i.isLt)
      simp [hne]
    next _ => rfl

lemma bulkFiniteLower_pow_embedding (n : ℕ) (y₀ : ℝ) (c : Fin (n+1) → ℂ) (k : ℕ) :
    ((bulkFiniteLower (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num))^k) (bulkFiniteEmbedding n y₀ c) =
      bulkFiniteEmbedding n y₀ ((shift (n+1)^k).mulVec c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,ih,bulkFiniteLower_embedding,pow_succ',
      Matrix.mulVec_mulVec]

theorem bulkFiniteTranslation_embedding (n : ℕ) (y₀ u : ℝ) (c : Fin (n+1) → ℂ) :
    bulkFiniteTranslation (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) u (bulkFiniteEmbedding n y₀ c) =
      bulkFiniteEmbedding n y₀ ((poly (n+1) (coeff u)).mulVec c) := by
  unfold bulkFiniteTranslation
  rw [bulkOp_exp_eval]
  simp_rw [smul_pow,ContinuousLinearMap.smul_apply,bulkFiniteLower_pow_embedding,smul_smul]
  rw [tsum_eq_sum (s := Finset.range (n+1))]
  · unfold poly coeff
    simp_rw [Matrix.sum_mulVec,Matrix.smul_mulVec,map_sum,map_smul,div_eq_mul_inv,mul_comm _ ((_ : ℂ)⁻¹)]
  · intro k hk
    have hk' : n+1 ≤ k := Nat.le_of_not_gt (fun hk' => hk (Finset.mem_range.mpr hk'))
    have hz : shift (n+1)^k = 0 := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hk'
      rw [hd,pow_add,shift_nilpotent,zero_mul]
    simp [hz]

lemma bulkFiniteEmbedding_unit (n : ℕ) (y₀ : ℝ) (j : Fin (n+1)) :
    bulkFiniteEmbedding n y₀ (Pi.single j 1) =
      bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀ j.val := by
  change (∑ i : Fin (n+1), (Pi.single j 1 : Fin (n+1) → ℂ) i • bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀ i.val) = _
  simp [Pi.single_apply,ite_smul,Finset.sum_ite_eq']

lemma bulkPhysicalValue_official_mode (N : ℝ) (hN : 0 < N) (y₀ v : ℝ) (k : ℕ) :
    bulkPhysicalValue N y₀ k v = (((√N)⁻¹ : ℝ):ℂ) *
      modeValue N k (bulkChart N y₀ v) := by
  rw [bulkPhysicalValue_normalization N hN]
  unfold modeValue normMode bulkHermiteValue gaussFactor
  rw [eval_mul,eval_C,eval_qN_real]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs, Complex.ofReal_mul, Complex.ofReal_div]
  unfold bulkGaussian
  push_cast
  ring

theorem bulk_actual_finite_column_mode (n : ℕ) (y₀ u v : ℝ) (j : Fin (n+1)) :
    ⟪bulkFiniteEval n y₀ u v,bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀ j.val⟫_ℂ =
      (((√(bulkN n))⁻¹:ℝ):ℂ) *
        shiftedMode (bulkN n) j.val u (bulkChart (bulkN n) y₀ v) := by
  unfold bulkFiniteEval
  rw [← bulkFiniteTranslation_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [← bulkFiniteEmbedding_unit n y₀ j,bulkFiniteTranslation_embedding,bulkRawEvaluationVector_apply]
  rw [Matrix.mulVec_single_one]
  have hsum : ∀ c : Fin (n+1) → ℂ, bulkFiniteSchwartz n y₀ (bulkFiniteEmbedding n y₀ c) v =
      ∑ i : Fin (n+1), c i * bulkPhysicalValue (bulkN n) y₀ i.val v := by
    intro c
    unfold bulkFiniteSchwartz
    let ev : 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ := {
      toFun := fun g => g v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    change ev (∑ i ∈ Finset.range (n+1), _) = _
    simp only [map_sum,map_smul,smul_eq_mul]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp only [bulkFiniteEmbedding_coeff,dif_pos i.isLt]
    rw [show ev _ = _ from bulkPhysicalSchwartz_apply _ _ _ _ _]
  rw [hsum]
  simp_rw [bulkPhysicalValue_official_mode _ (bulkN_pos n),mul_left_comm _ (((√(bulkN n))⁻¹:ℝ):ℂ)]
  rw [← Finset.mul_sum]
  congr 1
  have hn : 0 < n+1 := by omega
  have hm : (↑(n+1) : ℝ) = bulkN n := by unfold bulkN; push_cast; rfl
  have hmode := Tpoly_modeValue (n+1) hn u (bulkChart (bulkN n) y₀ v) j
  rw [hm] at hmode
  simp only [Matrix.col_apply]
  rw [← hmode]
  symm
  exact shiftedMode_exp (n+1) j.val (bulkN n) u (bulkChart (bulkN n) y₀ v) (bulkN_pos n) j.isLt

#print axioms bulk_actual_finite_column_mode
end
end GinibreWall
