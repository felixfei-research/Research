import LLLActualRepairRate
import LLLComparatorTraceBound
import LLLDetectorAverageError
import LLLPolarizedGround
import LLLActivationAlgebra
open Filter
open scoped Topology BigOperators
namespace LLLCharge
noncomputable section

private theorem detector_residual_smaller {N M K C : ℝ} (hm : 1≤M) (hN : 0≤N) (hN' : N≤2*M)
    (hK : 0≤K) (hC : 0<C) (hb : 272*C*K^2≤M) :
    let ε := K/M^5
    M*(2*(N*(2*M)*ε)^2 + 2*(M*ε)^2)≤1/(8*C) := by
  intro ε
  have hp : 0<M := by linarith
  have hε : 0≤ε := by dsimp [ε]; positivity
  have h₁ := mul_le_mul_of_nonneg_right hN' (show 0≤2*M*ε by positivity)
  have H : N*(2*M)*ε ≤ (2*M)*(2*M)*ε := by simpa [mul_assoc] using h₁
  have G := pow_le_pow_left₀ (by positivity : 0≤N*(2*M)*ε) H 2
  have hR : M*(2*(N*(2*M)*ε)^2 + 2*(M*ε)^2) ≤ 34*K^2/M := by
    calc
      _ ≤ M*(2*((2*M)*(2*M)*ε)^2 + 2*(M*ε)^2) := by nlinarith only [mul_le_mul_of_nonneg_left G (by positivity : 0≤2*M)]
      _ = 32*K^2/M^5 + 2*K^2/M^7 := by dsimp [ε]; field_simp; ring
      _ ≤ 32*K^2/M + 2*K^2/M := by
        apply add_le_add
        · exact div_le_div_of_nonneg_left (by positivity) hp (by simpa using pow_le_pow_right₀ hm (show 1≤5 by decide))
        · exact div_le_div_of_nonneg_left (by positivity) hp (by simpa using pow_le_pow_right₀ hm (show 1≤7 by decide))
      _ = _ := by ring
  refine hR.trans ?_
  apply (le_div_iff₀ (by positivity : 0<8*C)).mpr
  apply (le_of_eq_of_le (show 34*K^2/M*(8*C)=(272*C*K^2)/M by ring) ?_)
  exact (div_le_one hp).mpr hb

private theorem normalized_sector_card_le {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {ψ : (I → spinOrb m) → ℂ} (hψ : Antisymmetric ψ) (hn : (∑ x, ‖ψ x‖^2)=1) :
    (Fintype.card I : ℝ)≤2*((m:ℝ)+1) := by
  have h : ∃ x, ψ x≠0 := by
    by_contra! H
    simp [H] at hn
  obtain ⟨x,hx⟩ := h
  have H := Fintype.card_le_of_injective x (antisym_support_injective hψ hx)
  change Fintype.card I ≤ Fintype.card (Fin (m+1) × Fin 2) at H
  simp only [Fintype.card_prod,Fintype.card_fin] at H
  have H' : (Fintype.card I:ℝ) ≤ ((m:ℝ)+1)*2 := by exact_mod_cast H
  linarith

set_option maxHeartbeats 1500000 in
theorem actual_LLL_charge_activation :
    ∃ κ c : ℝ, 0<κ ∧ 0<c ∧ ∀ᶠ m : ℕ in atTop, ∀ a L : ℝ,
      0<a → a≤1 → 1≤L → ((m+1:ℕ):ℝ)*a=L → ((m+1:ℕ):ℝ)*a^2=2*Real.pi →
      ∀ (I : Type) [Fintype I] [DecidableEq I] (ψ : (I → spinOrb m) → ℂ),
        Antisymmetric ψ → (∑ x, ‖ψ x‖^2)=1 →
        let d := |(Fintype.card I:ℝ)-((m:ℝ)+1)|
        1≤d → d≤κ*((m:ℝ)+1) → c*d ≤ coulombSpinEnergy a ψ := by
  let r : ℝ := 1/4
  let ρ : ℝ := 1/2
  have hr : 0<r := by norm_num [r]
  have hr2 : r<1/2 := by norm_num [r]
  obtain ⟨Ka,hKa,HA⟩ := genuine_detector_repair_rate hr (show r<ρ by norm_num [r,ρ])
    (show ρ<1 by norm_num [ρ])
  obtain ⟨Qu,HQ⟩ := actual_spin_detector_coulomb_upper hr (show r<1 by norm_num [r])
  let Q := max Qu 1
  have hQ : 0<Q := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C := occupationConst r
  have hC : 0<C := by norm_num [C,occupationConst,r]
  let T := ((1-r)⁻¹+Ka)^2
  let κ := 1/(8*C*(T+1))
  have hκ : 0<κ := by dsimp [κ,T]; positivity
  refine ⟨κ,1/(4*C*Q),hκ,by positivity,?_⟩
  have H₁ : ∀ᶠ m : ℕ in atTop, 272*C*Ka^2≤((m:ℝ)+1) := by
    have H := (tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ))) (272*C*Ka^2)
    filter_upwards [H] with m hm
    linarith
  have H₂ : ∀ᶠ m : ℕ in atTop, m+1 ∈ {M | ∀ m : ℕ, M=m+1 → ∀ L a : ℝ,
      1≤L → 0<a → a≤1 → (M:ℝ)*a=L → (M:ℝ)*a^2=2*Real.pi →
      let J := logWindow (5/(-Real.log ρ)) M
      0<J ∧ J≤M ∧ ∃ V : Matrix (Fin (m+1)) (Fin J) ℂ, V.conjTranspose*V=1 ∧
        ∀ i k : Fin (m+1),
          ‖detectorEntry (M:=m+1) r L a i k - (repairedComparator r V) i k‖ ≤ Ka/(M:ℝ)^5} := by
    exact (tendsto_add_atTop_nat 1).eventually HA
  filter_upwards [H₁,H₂] with m hlarge hrep
  intro a L ha ha' hL hgrid harea I _ _ ψ hψ hn d hd hdκ
  let M : ℝ := (m:ℝ)+1
  let N : ℝ := Fintype.card I
  have hm : 1≤M := by dsimp [M]; have H := Nat.cast_nonneg (α:=ℝ) m; linarith
  have hm0 : 0<M := by linarith
  let ε := Ka/M^5
  have hε : 0≤ε := by dsimp [ε]; positivity
  obtain ⟨hJ,hJM,V,hV,hVerr⟩ := hrep m rfl L a hL ha ha' hgrid harea
  let A : Matrix (Fin (m+1)) (Fin (m+1)) ℂ := detectorEntry (M:=m+1) r L a
  let B := repairedComparator r V
  have hD (i j : Fin (m+1)) : ‖(A-B) i j‖≤ε := by
    rw [Matrix.sub_apply]
    simpa [A,B,ε,M,Nat.cast_succ] using hVerr i j
  let F := coulombSpinEnergy a ψ
  have hF : 0≤F := coulombSpinEnergy_nonnegative a ψ
  have HU := HQ m I a L ha hL hgrid harea ψ hn
  change averageDetector A ψ ≤ _ at HU
  have Htrace : ‖A.trace‖ ≤ (1-r)⁻¹+Ka := by
    have HB := repaired_comparator_trace_upper hJM hr.le (show r<1 by norm_num [r]) V hV
    have HE := matrixTrace_max_entry (A-B) hD
    rw [Matrix.trace_sub,Fintype.card_fin,Nat.cast_succ] at HE
    have Hε : M*ε ≤ Ka := by
      dsimp [ε]
      have HV : M≤M^5 := by simpa using pow_le_pow_right₀ hm (show 1≤5 by decide)
      have HH := mul_le_mul_of_nonneg_right HV hKa
      have E' : M*(Ka/M^5) = (M*Ka)/M^5 := by ring
      rw [E']
      apply (div_le_iff₀ (by positivity : 0<M^5)).mpr
      simpa [mul_comm] using HH
    calc
      _ ≤ ‖A.trace-B.trace‖+‖B.trace‖ := by
        nth_rw 1 [← sub_add_cancel A.trace B.trace]
        exact norm_add_le _ _
      _ ≤ _ := by change ‖A.trace-B.trace‖ ≤ M*ε at HE; linarith
  have Hd : ‖(Fintype.card I:ℂ)/(m+1)-1‖=d/M := by
    have H : (Fintype.card I:ℂ)/(m+1)-1 = (((N-M)/M:ℝ):ℂ) := by
      dsimp [N,M]
      push_cast
      have H : (m+1:ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero m
      field_simp
    rw [H,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hm0]
  have Hup : averageDetector A ψ ≤ T*(d/M)^2+(Q/M)*F := by
    refine HU.trans ?_
    change ‖A.trace*((Fintype.card I:ℂ)/(m+1)-1)‖^2+Qu/M*F ≤ _
    rw [norm_mul,mul_pow,Hd]
    exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) Htrace 2) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) hm0.le) hF)
  let E := 2*(N*(2*M)*ε)^2+2*(M*ε)^2
  have Ht : averageDetector B ψ ≤ 2*(averageDetector A ψ+E) :=
    detector_average_error A B hε hD ψ hn
  have Hlower := repairedComparator_actual_sector_lower hJM hJ hr hr2 V hV hψ hn
  change M*d ≤ C*(∑ g : Fin (m+1) × Fin (m+1), ∑ x, ‖detectorShiftTerm B ψ g x‖^2) at Hlower
  have Hlb : d ≤ C*M*averageDetector B ψ := by
    unfold averageDetector
    change d ≤ C*M*((∑ g : Fin (m+1) × Fin (m+1), ∑ x, ‖detectorShiftTerm B ψ g x‖^2)/M^2)
    rw [show ∀ s : ℝ, C*M*(s/M^2) = (C*s)/M by intro s; field_simp]
    exact (le_div_iff₀ hm0).mpr (by simpa [mul_comm] using Hlower)
  have hEt : M*E ≤ 1/(8*C) :=
    detector_residual_smaller hm (by dsimp [N]; positivity) (normalized_sector_card_le hψ hn) hKa hC hlarge
  have Hmain : d ≤ 2*C*(T*d^2/M+Q*F+M*E) := by
    have H := Hlb.trans (mul_le_mul_of_nonneg_left
      (Ht.trans (mul_le_mul_of_nonneg_left (add_le_add_right Hup E) (by norm_num)))
      (by positivity : 0≤C*M))
    refine H.trans_eq ?_
    field_simp
    <;> ring
  have He := coulomb_activation_absorption hm0 hd hC (sq_nonneg _) hQ
    (by simpa [κ,div_eq_mul_inv,mul_comm] using hdκ) hEt Hmain
  simpa only [div_eq_mul_inv,mul_comm,one_mul] using He

#print axioms actual_LLL_charge_activation
end
end LLLCharge
