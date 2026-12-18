import GibbsTransfer
open scoped BigOperators
namespace GibbsFit
variable {V : Type*} [Fintype V] [Nonempty V]

theorem matApply_mono (A : V → V → ℝ) (ha : ∀ i j, 0 ≤ A i j) (u v : V → ℝ)
    (h : ∀ i, u i ≤ v i) (i : V) :
    matApply A u i ≤ matApply A v i :=
  Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (ha i j))

theorem ratio_witness (u v : V → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    ∃ a : ℝ, 0 < a ∧ (∀ i, u i ≤ a*v i) ∧ ∃ i, u i = a*v i := by
  classical
  let a := Finset.univ.sup' Finset.univ_nonempty (fun j => u j/v j)
  obtain ⟨j,_,hh⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset V).Nonempty) (fun j => u j/v j)
  change a = u j/v j at hh
  refine ⟨a,by rw [hh]; exact div_pos (hu j) (hv j), ?_,j,?_⟩
  · exact fun i => (div_le_iff₀ (hv i)).mp (Finset.le_sup' (fun j => u j/v j) (Finset.mem_univ i))
  · rw [hh,div_mul_cancel₀ _ (hv j).ne']

theorem eigen_le_of_positive_super (A : V → V → ℝ) (ha : ∀ i j, 0 ≤ A i j)
    (u v : V → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (l C : ℝ)
    (he : ∀ i, matApply A u i = l*u i) (hb : ∀ i, matApply A v i ≤ C*v i) : l ≤ C := by
  obtain ⟨a,ha₀,he₂,i,hi⟩ := ratio_witness u v hu hv
  have ht := matApply_mono A ha u (a • v) he₂ i
  rw [he,mat_apply_smul] at ht
  have hb' := ht.trans (mul_le_mul_of_nonneg_left (hb i) ha₀.le)
  rw [mul_left_comm a C,← hi] at hb'
  by_contra! h
  exact (not_lt_of_ge hb') (mul_lt_mul_of_pos_right h (hu i))

theorem mat_power_super (A : V → V → ℝ) (ha : ∀ i j, 0 ≤ A i j)
    (v : V → ℝ) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ i, matApply A v i ≤ C*v i) :
    ∀ n i, matApply (matPower A n) v i ≤ C^n * v i := by
  intro n i
  induction n generalizing i with
  | zero =>
    rw [matApply_power]
    simp
  | succ n ih =>
    have h : matApply (matPower A (n+1)) v = matApply A (matApply (matPower A n) v) :=
      matApply_prod A (matPower A n) v
    rw [h]
    have ht := matApply_mono A ha (matApply (matPower A n) v) ((C^n : ℝ) • v) ih i
    rw [mat_apply_smul] at ht
    calc
      _ ≤ C^n * matApply A v i := ht
      _ ≤ C^n * (C*v i) := mul_le_mul_of_nonneg_left (hb i) (pow_nonneg hC _)
      _ = _ := by rw [pow_succ,mul_assoc]

theorem primitive_eigen_lt_of_strict_super (A : V → V → ℝ) (ha : ∀ i j, 0 ≤ A i j)
    (n : ℕ) (hp : ∀ i j, 0 < matPower A n i j)
    (u v : V → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (l C : ℝ)
    (hl : 0 < l) (hC : 0 < C)
    (he : ∀ i, matApply A u i = l*u i) (hb : ∀ i, matApply A v i ≤ C*v i)
    (hs : ∃ i, matApply A v i < C*v i) : l < C := by
  by_contra! hCL
  obtain ⟨a,ha₀,ht,j,hj⟩ := ratio_witness u v hu hv
  let B := matPower A n
  have hBA (i : V) : matApply B (matApply A v) i < C^(n+1)*v i := by
    have ht₀ := positive_mat_strict B hp (matApply A v) (C • v) hb hs i
    rw [mat_apply_smul] at ht₀
    refine ht₀.trans_le ?_
    calc
      C * matApply B v i ≤ C*(C^n*v i) :=
        mul_le_mul_of_nonneg_left (mat_power_super A ha v C hC.le hb n i) hC.le
      _ = _ := by rw [pow_succ']; ring
  have hePow (k : ℕ) : matApply (matPower A k) u = (l^k : ℝ) • u := by
    induction k with
    | zero => rw [matApply_power]; simp
    | succ k ih =>
      change matApply (matProd A (matPower A k)) u = _
      rw [matApply_prod,ih]
      funext i
      rw [mat_apply_smul,he]
      change _ = l^(k+1)*u i
      rw [pow_succ,mul_assoc]
  have hmono : matApply B (matApply A u) j ≤ a * matApply B (matApply A v) j := by
    have hA (i : V) : matApply A u i ≤ a * matApply A v i := by
      have hi := matApply_mono A ha u (a • v) ht i
      rwa [mat_apply_smul] at hi
    have hB := matApply_mono B (fun i k => (hp i k).le) _ (a • matApply A v) hA j
    rwa [mat_apply_smul] at hB
  have hres := hmono.trans_lt (mul_lt_mul_of_pos_left (hBA j) ha₀)
  have he₁ : matApply A u = l • u := funext he
  rw [he₁,mat_apply_smul,show B = matPower A n by rfl,hePow] at hres
  change l * (l^n * u j) < a * (C^(n+1)*v j) at hres
  rw [← mul_assoc,← pow_succ',mul_left_comm a (C^(n+1)),← hj] at hres
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC.le hCL _) (hu j).le)) hres
end GibbsFit
