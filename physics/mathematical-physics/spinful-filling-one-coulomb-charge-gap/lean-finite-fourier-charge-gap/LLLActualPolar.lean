import LLLPolarRepair

open Filter
open scoped Topology BigOperators
namespace LLLCharge
noncomputable section

def centeredRow (M : ℕ) : Fin M ≃ {p // p ∈ centeredWindow M} :=
  Fintype.equivOfCardEq (by simp [centeredWindow_card])

def sampledColumns (C : ℝ) (M : ℕ) (L a : ℝ) :
    Matrix (Fin M) (Fin (logWindow C M)) ℂ :=
  fun i j => (periodize L a j.val (a*((centeredRow M i).val:ℝ)) : ℂ)

theorem actual_sampledColumns_gram (C : ℝ) (M : ℕ) (L a : ℝ) :
    (sampledColumns C M L a).conjTranspose * sampledColumns C M L a =
      actual_log_gram C M L a := by
  ext j k
  unfold actual_log_gram actual_sampled_gram sampledColumns
  rw [Matrix.mul_apply,Complex.ofReal_sum]
  simp only [Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul]
  rw [← Finset.sum_attach (s := centeredWindow M)]
  exact Equiv.sum_comp (centeredRow M) (fun i : {p // p ∈ centeredWindow M} =>
    ((periodize L a j.val (a*(i.val:ℝ))*periodize L a k.val (a*(i.val:ℝ)) : ℝ) : ℂ))

theorem sampled_gram_hermitian (C : ℝ) (M : ℕ) (L a : ℝ) :
    ((sampledColumns C M L a).conjTranspose * sampledColumns C M L a).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem eventually_actual_polar_repair {C : ℝ} (hC : 0≤C) :
    ∀ᶠ M : ℕ in atTop, ∀ L a : ℝ, 0<a → a≤1 →
      (M:ℝ)*a=L → (M:ℝ)*a^2=2*Real.pi →
      ∃ V : Matrix (Fin M) (Fin (logWindow C M)) ℂ, V.conjTranspose*V=1 ∧
        V = sampledColumns C M L a *
          ((sampled_gram_hermitian C M L a).eigenvectorUnitary : Matrix (Fin (logWindow C M)) (Fin (logWindow C M)) ℂ) *
            Matrix.diagonal (fun i => ((Real.sqrt ((sampled_gram_hermitian C M L a).eigenvalues i) : ℂ)⁻¹)) := by
  have HM : ∀ᶠ M : ℕ in atTop, fullGramConstant + 1 ≤ (M:ℝ) :=
    (tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ))) (fullGramConstant+1)
  filter_upwards [actual_logarithmic_gram_action hC,logWindow_power_le hC,HM,
    eventually_ge_atTop (1:ℕ)] with M Haction Hwindow Hbig Hm
  intro L a ha ha' hML hMa
  let U := sampledColumns C M L a
  let G := U.conjTranspose*U
  have hG : G.IsHermitian := sampled_gram_hermitian C M L a
  let ε := (logWindow C M:ℝ)*fullGramConstant/(M:ℝ)^7
  have he0 : 0≤ε := by dsimp [ε]; have H := fullGramConstant_nonneg; positivity
  have hm : (1:ℝ)≤M := by exact_mod_cast Hm
  have hjM : (logWindow C M:ℝ)≤M := by
    have J := pow_small_from_pow32 (show 1≤(logWindow C M:ℝ)+18 by have hh : (0:ℝ)≤logWindow C M := Nat.cast_nonneg _; linarith) Hwindow (k := 1) (by decide)
    simp only [pow_one] at J
    linarith
  have he1 : ε<1 := by
    dsimp [ε]
    apply (div_lt_one (by positivity)).mpr
    have H := mul_le_mul_of_nonneg_right hjM fullGramConstant_nonneg
    have P : (M:ℝ)^2≤(M:ℝ)^7 := pow_le_pow_right₀ hm (by decide)
    have E : (M:ℝ)*fullGramConstant < (M:ℝ)^2 := by
      rw [pow_two]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    exact H.trans_lt (E.trans_le P)
  have H : ∀ x : Fin (logWindow C M) → ℂ,
      (∑ i, ‖(G-1).mulVec x i‖^2) ≤ ε^2*(∑ i, ‖x i‖^2) := by
    intro x
    unfold G U ε
    rw [actual_sampledColumns_gram]
    exact Haction L a ha ha' hML hMa x
  have E := gram_eigenvalues_near_one G hG he0 H
  obtain ⟨V,hV,hVf⟩ := exists_isometric_gram_repair U hG (fun i => by
    have u := (abs_le.mp (E i)).1
    linarith)
  exact ⟨V,hV,hVf⟩

#print axioms eventually_actual_polar_repair
end
end LLLCharge
