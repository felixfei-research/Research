import LLLRepairEntryRate
open Filter
open scoped Topology BigOperators
namespace LLLCharge
noncomputable section

set_option maxHeartbeats 1200000 in
theorem genuine_detector_repair_at
    (m : ℕ) {r C K a L : ℝ} (hr : 0<r) (hr1 : r<1) (hC : 0<C)
    (hK : 0≤K) (hL : 1≤L) (ha : 0<a) (ha' : a≤1)
    (hgrid : ((m+1:ℕ):ℝ)*a=L) (HM : 2≤m+1)
    (Hlarge : 2*fullGramConstant+1≤((m+1:ℕ):ℝ))
    (Hpow : ((logWindow C (m+1):ℝ)+18)^32≤((m+1:ℕ):ℝ))
    (Hact : ∀ z : Fin (logWindow C (m+1)) → ℂ,
      (∑ i, ‖((actual_log_gram C (m+1) L a-1).mulVec z) i‖^2) ≤
       ((logWindow C (m+1):ℝ)*fullGramConstant/((m+1:ℕ):ℝ)^7)^2 * (∑ i, ‖z i‖^2))
    (HT : ∀ i k : ZMod (m+1),
      let U := residueSampledColumns C (m+1) L a
      ‖detectorEntry r L a i k -
        (U*Matrix.diagonal (fun j : Fin (logWindow C (m+1)) => (r:ℂ)^j.val)*U.conjTranspose) i k‖
        ≤ a*K*((m+1:ℕ):ℝ)^(-(5:ℝ))) :
    let J := logWindow C (m+1)
    0<J ∧ J≤m+1 ∧ ∃ V : Matrix (Fin (m+1)) (Fin J) ℂ, V.conjTranspose*V=1 ∧
      ∀ i k : Fin (m+1), ‖detectorEntry (M:=m+1) r L a i k - (repairedComparator r V) i k‖ ≤
       (K+6*fullGramConstant*sampleConst^2/(1-r))/((m+1:ℕ):ℝ)^5 := by
  intro J
  let M := m+1
  let G := fullGramConstant
  let Q := 6*G*sampleConst^2/(1-r)
  have hg := fullGramConstant_nonneg
  have hQ : 0≤Q := by dsimp [Q,G]; exact div_nonneg (by positivity) (sub_pos.mpr hr1).le
  let U : Matrix (Fin M) (Fin J) ℂ := residueSampledColumns C M L a
  let Gm := U.conjTranspose*U
  have hGm : Gm.IsHermitian := by unfold Gm Matrix.IsHermitian; rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hm : 1≤(M:ℝ) := by exact_mod_cast (show 1≤M by dsimp [M]; omega)
  have hM2 : 1<(M:ℝ) := by exact_mod_cast (show 1<M by dsimp [M]; omega)
  have hJ : 0<J := Nat.ceil_pos.mpr (mul_pos hC (Real.log_pos hM2))
  let Y : ℝ := (J:ℝ)+18
  have hy : 1≤Y := by dsimp [Y]; have H := Nat.cast_nonneg (α:=ℝ) J; linarith
  have HY (k : ℕ) (hk : k≤32) : Y^k≤(M:ℝ) := pow_small_from_pow32 hy Hpow hk
  have hjM : (J:ℝ)≤M := by have H := HY 1 (by norm_num); simp [Y] at H; linarith
  have hjM' : J≤M := by exact_mod_cast hjM
  let ε : ℝ := (J:ℝ)*G/(M:ℝ)^7
  have hε : 0≤ε := by dsimp [ε,G]; positivity
  have eG : ε≤G/(M:ℝ)^6 := by
    have H := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hjM hg) (by positivity : 0≤(M:ℝ)^7)
    refine H.trans_eq ?_
    have hm' : (M:ℝ)≠0 := by linarith
    field_simp
    rfl
  have hgM : 2*G≤(M:ℝ) := by linarith
  have hb : 2*G≤(M:ℝ)^4 := hgM.trans (by simpa using (pow_le_pow_right₀ hm (show 1≤4 by norm_num)))
  have hdelta : (J:ℝ)^2*(2*ε)≤1 := by
    have hj2 := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) J) hjM 2
    have HH := mul_le_mul hj2 (mul_le_mul_of_nonneg_left eG (by norm_num : (0:ℝ)≤2))
      (by positivity) (by positivity)
    refine HH.trans ?_
    have hn : (M:ℝ)≠0 := by linarith
    apply (le_of_eq_of_le (show (M:ℝ)^2*(2*(G/(M:ℝ)^6)) = (2*G)/(M:ℝ)^4 by field_simp) ?_)
    exact (div_le_one (by positivity)).mpr hb
  have hε' : ε≤1/2 := by
    have hJ1 : 1≤(J:ℝ) := by exact_mod_cast hJ
    have Hj := pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) hJ1 2
    have K := mul_le_mul_of_nonneg_right Hj (show 0≤2*ε by positivity)
    norm_num at K
    linarith
  have haction : ∀ z : Fin J → ℂ, (∑ i, ‖((Gm-1).mulVec z) i‖^2) ≤ ε^2 * (∑ i, ‖z i‖^2) := by
    intro z
    unfold Gm U
    rw [residueSampledColumns_gram]
    exact Hact z
  have hEig := gram_eigenvalues_near_one Gm hGm hε haction
  have hpos (j : Fin J) : 0<hGm.eigenvalues j := by
    have hh := (abs_le.mp (hEig j)).1
    linarith
  let V := U*polarRight hGm
  refine ⟨hJ,hjM',V,polarRight_isometry U hGm hpos,?_⟩
  intro i k
  let R := Real.sqrt a*sampleConst*Y^2
  have hR : 0≤R := by unfold R sampleConst; positivity
  have hUR (u : Fin M) (j : Fin J) : ‖U u j‖≤R := by
    unfold U
    rw [residueSampledColumns_apply,Complex.norm_real,Real.norm_eq_abs]
    have H := centeredWindow_inside ha hgrid (centeredResidue_mem (M:=M) u)
    have H' := actual_periodized_sample_bound (a:=a) j.val (x := (centeredResidue (M:=M) u:ℝ)*a) hL (by simpa [mul_comm] using H)
    refine H'.trans ?_
    unfold R
    apply mul_le_mul_of_nonneg_left _ (by unfold sampleConst; positivity)
    apply pow_le_pow_left₀ (by positivity)
    have h := (Nat.cast_le (α:=ℝ)).2 j.isLt.le
    dsimp [Y]
    linarith
  have hb' : (J:ℝ)^2*R^2 ≤ a*sampleConst^2*(M:ℝ) := by
    have HJ : (J:ℝ)^2≤Y^2 := pow_le_pow_left₀ (by positivity) (by dsimp [Y]; linarith) _
    unfold R
    rw [mul_pow,mul_pow,Real.sq_sqrt ha.le]
    calc
      _ = (a*sampleConst^2)*((J:ℝ)^2*(Y^2)^2) := by ring
      _ ≤ (a*sampleConst^2)*(Y^6) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ ≤ Y^2*(Y^2)^2 := mul_le_mul_of_nonneg_right HJ (by positivity)
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (HY 6 (by norm_num)) (by positivity)
  let T := U*Matrix.diagonal (fun j : Fin J => (r:ℂ)^j.val)*U.conjTranspose
  have Ht := HT i k
  change ‖detectorEntry (M:=m+1) r L a i k-T i k‖ ≤ _ at Ht
  rw [show (-(5:ℝ)) = -((5:ℕ):ℝ) by norm_num,Real.rpow_neg (by positivity),Real.rpow_natCast] at Ht
  have Hrep := repaired_sample_entry_rate hr.le hr1 hm hε hε' hdelta eG hR hb' U hGm hEig hUR i k
  change ‖(T-repairedComparator r V) i k‖ ≤ Q*a/(M:ℝ)^5 at Hrep
  rw [Matrix.sub_apply] at Hrep
  let A : Matrix (Fin M) (Fin M) ℂ := detectorEntry (M:=m+1) r L a
  change ‖A i k-(repairedComparator r V) i k‖ ≤ _
  have HE : A i k-(repairedComparator r V) i k =
      (A i k-T i k)+(T i k-(repairedComparator r V) i k) := by ring
  rw [HE]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add Ht Hrep).trans ?_
  have HH := mul_le_mul_of_nonneg_left ha' (show 0≤K+Q by positivity)
  apply (le_of_eq_of_le (show a*K*((M:ℝ)^5)⁻¹+Q*a/(M:ℝ)^5 = (K+Q)*a/(M:ℝ)^5 by ring) ?_)
  exact div_le_div_of_nonneg_right (by simpa using HH) (by positivity)


theorem genuine_detector_repair_rate {r ρ : ℝ} (hr : 0<r) (hρ : r<ρ) (hρ' : ρ<1) :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ M : ℕ in atTop, ∀ m : ℕ, M=m+1 → ∀ L a : ℝ,
      1≤L → 0<a → a≤1 → (M:ℝ)*a=L → (M:ℝ)*a^2=2*Real.pi →
      let J := logWindow (5/(-Real.log ρ)) M
      0<J ∧ J≤M ∧ ∃ V : Matrix (Fin (m+1)) (Fin J) ℂ, V.conjTranspose*V=1 ∧
        ∀ i k : Fin (m+1),
          ‖detectorEntry (M:=m+1) r L a i k - (repairedComparator r V) i k‖ ≤ K/(M:ℝ)^5 := by
  let C := 5/(-Real.log ρ)
  have hρ0 := hr.trans hρ
  have hC : 0<C := div_pos (by norm_num) (neg_pos.mpr (Real.log_neg hρ0 hρ'))
  obtain ⟨K,hK,HT⟩ := genuine_detector_truncation_error hr hρ hρ' (by norm_num : (0:ℝ)≤5)
  have hg := fullGramConstant_nonneg
  let G := fullGramConstant
  let Q := 6*G*sampleConst^2/(1-r)
  have hQ : 0≤Q := by dsimp [Q,G]; exact div_nonneg (by positivity) (sub_pos.mpr (hρ.trans hρ')).le
  refine ⟨K+Q,add_nonneg hK hQ,?_⟩
  have Hbig : ∀ᶠ M : ℕ in atTop, 2*G+1≤(M:ℝ) :=
    (tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ))) (2*G+1)
  filter_upwards [actual_logarithmic_gram_action hC.le,logWindow_power_le hC.le,Hbig,
    eventually_ge_atTop (2:ℕ)] with M Hact Hpow Hlarge HM
  intro m he
  subst M
  intro L a hL ha ha' hgrid harea
  exact genuine_detector_repair_at m hr (hρ.trans hρ') hC hK hL ha ha' hgrid HM
    Hlarge Hpow (Hact L a ha ha' hgrid harea) (HT (m+1) L a hL ha hgrid)

#print axioms genuine_detector_repair_rate
end
end LLLCharge
