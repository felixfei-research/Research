import KleinGordonBorelMajorant

open Finset
open scoped BigOperators
namespace KGActual

/-- If previous actual Fourier coefficients obey a geometric envelope and the
radius and degree satisfy the explicit inequalities, the next actual coefficient
obeys that envelope. The noncentral term and full nonlinear central correction
are both controlled, using the beta-weight decay from the entire odd source. -/
theorem constructedBorel_envelope_step (c : ℕ→ℂ) (B R C q : ℝ)
    (hB : 0<B) (hR : 1≤R) (hC : 0≤C) (hq : 0≤q) (hsmall : q*B/R≤1/2)
    (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (m : ℕ) (hm : 2≤m)
    (hlargeR : 2*(B+8*C*(q*B)^3)≤B*R^2)
    (hlargeM : 8*(8*C*(q*B)^3)≤B*(m:ℝ))
    (ih : ∀ k<m,fourierL1 (constructedBorel c k)≤B*R^k) :
    fourierL1 (constructedBorel c m)≤B*R^m := by
  let U := lowerPrefix c m
  let K := 8*C*(q*B)^3
  have hK : 0≤K := by dsimp [K]; positivity
  have hRp : 0<R := by linarith
  have hmr : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hU : ∀ k,fourierL1 (U k)≤B*R^k := by
    intro k
    by_cases hk : k<m
    · change fourierL1 (lowerPrefix c m k)≤_
      rw [←constructedBorel_low c m k hk]
      exact ih k hk
    · simp only [U,lowerPrefix,hk,if_false,fourierL1_zero]
      positivity
  have hsrc := borelSource_geometric c U B R C q hB.le hRp hC hq hsmall hc hU m hm
  have hsrc' : fourierL1 (borelSource c U m)≤K*R^(m-2) := by
    refine hsrc.trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ hmr).mpr
    have hm1 : 1≤(m:ℝ) := by exact_mod_cast (by omega : 1≤m)
    change K≤K*(m:ℝ)
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hm1)]
  have hh : fourierL1 (highStep c U m)≤(B/2)*R^m := by
    calc
      _ ≤ fourierL1 (U (m-2)-borelSource c U m) := fourierL1_noncentral_le _
      _ ≤ fourierL1 (U (m-2))+fourierL1 (borelSource c U m) := fourierL1_sub_le _ _
      _ ≤ B*R^(m-2)+K*R^(m-2) := add_le_add (hU _) hsrc'
      _ = (B+K)*R^(m-2) := by ring
      _ ≤ (B*R^2/2)*R^(m-2) := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity)
      _ = _ := by
        conv_rhs => rw [show m=2+(m-2) by omega,pow_add]
        ring
  have hH : ∀ k,fourierL1 (highExtension c U m k)≤B*R^k := by
    intro k
    by_cases hk : k=m
    · subst k
      rw [highExtension,if_pos rfl]
      exact hh.trans (by gcongr; linarith)
    · rw [highExtension,if_neg hk]
      exact hU k
  have hcorr := fourierL1_centralStep_le c U m hm
  have hsrcH := borelSource_geometric c (highExtension c U m) B R C q hB.le hRp hC hq hsmall hc hH (m+2) (by omega)
  have hcorr' : fourierL1 (central (centralStep c U m))≤(B/2)*R^m := by
    refine hcorr.trans ?_
    have hsrcH' : fourierL1 (borelSource c (highExtension c U m) (m+2))≤(K/((m:ℝ)+2))*R^m := by
      simpa [K,Nat.cast_add] using hsrcH
    refine (mul_le_mul_of_nonneg_left hsrcH' (by norm_num : 0≤(4:ℝ))).trans ?_
    rw [show (4:ℝ)*(K/((m:ℝ)+2)*R^m)=(4*K/((m:ℝ)+2))*R^m by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ (by positivity : 0<(m:ℝ)+2)).mpr
    change 4*K≤B/2*((m:ℝ)+2)
    have hLM : 8*K≤B*(m:ℝ) := by exact hlargeM
    linarith
  rw [constructedBorel_step c m hm]
  change fourierL1 (highStep c U m+central (centralStep c U m))≤_
  refine (fourierL1_add_le _ _).trans ?_
  exact (add_le_add hh hcorr').trans_eq (by ring)

/-- Actual formal solution of the full nonlinear Borel recurrence has a uniform
geometric Fourier ℓ¹ coefficient envelope whenever the odd coefficients are
exponentially bounded, as in the paper's analytic nonlinearities. No assumed
analytic convergence of the solution is used. -/
theorem constructedBorel_geometric_bound (c : ℕ→ℂ) (C q : ℝ)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    ∃ B R : ℝ, 0<B ∧ 1≤R ∧ ∀ m,fourierL1 (constructedBorel c m)≤B*R^m := by
  let B : ℝ := max 1 (fourierL1 leadFourier)
  have hB1 : 1≤B := le_max_left _ _
  have hB : 0<B := by linarith
  let K : ℝ := 8*C*(q*B)^3
  have hK : 0≤K := by dsimp [K];positivity
  obtain ⟨M,hM⟩ := exists_nat_ge (max 2 (8*K/B))
  have hM2 : 2≤M := by exact_mod_cast (le_max_left (2:ℝ) (8*K/B)).trans hM
  have hMB : 8*K≤B*(M:ℝ) := by
    have he := (div_le_iff₀ hB).mp ((le_max_right (2:ℝ) (8*K/B)).trans hM)
    simpa [mul_comm] using he
  let S : ℝ := ∑ k∈Finset.range M,fourierL1 (constructedBorel c k)
  have hS : 0≤S := Finset.sum_nonneg (fun k _=>fourierL1_nonneg _)
  let R : ℝ := 1+2*q*B+2*(B+K)/B+S/B
  have hqB : 0≤2*q*B := by positivity
  have hBK : 0≤2*(B+K)/B := by positivity
  have hSB : 0≤S/B := by positivity
  have hR1 : 1≤R := by dsimp [R]; linarith
  have hR : 0<R := by linarith
  have hsmall : q*B/R≤1/2 := by
    apply (div_le_iff₀ hR).mpr
    dsimp [R]
    linarith
  have hlargeR : 2*(B+K)≤B*R^2 := by
    have hr : 2*(B+K)/B≤R := by dsimp [R]; linarith
    have hr' := (div_le_iff₀ hB).mp hr
    have hpow : R≤R^2 := by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hR1)]
    have hx : 2*(B+K)≤B*R := by simpa [mul_comm] using hr'
    exact hx.trans (mul_le_mul_of_nonneg_left hpow hB.le)
  have hSR : S≤B*R := by
    have hh : S/B≤R := by dsimp [R];linarith
    have he := (div_le_iff₀ hB).mp hh
    simpa [mul_comm] using he
  refine ⟨B,R,hB,hR1,?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m<M
    · by_cases hm0 : m=0
      · subst m;rw [constructedBorel_zero,pow_zero,mul_one];exact le_max_right _ _
      · have hs : fourierL1 (constructedBorel c m)≤S := Finset.single_le_sum (fun _ _=>fourierL1_nonneg _) (Finset.mem_range.mpr hm)
        have hp : R≤R^m := by simpa using pow_le_pow_right₀ hR1 (by omega : 1≤m)
        exact hs.trans (hSR.trans (mul_le_mul_of_nonneg_left hp hB.le))
    · have hm2 : 2≤m := by omega
      have hMM : (M:ℝ)≤m := by exact_mod_cast (by omega : M≤m)
      have hLM : 8*K≤B*(m:ℝ) := hMB.trans (mul_le_mul_of_nonneg_left hMM hB.le)
      exact constructedBorel_envelope_step c B R C q hB hR1 hC hq hsmall hc m hm2 hlargeR hLM ih

/-- Absolute summability of the full Fourier ℓ¹ Taylor coefficient norm on a
strict positive disk. This gives a normally convergent Borel power series in
the Wiener completion, not just formal existence or coordinatewise bounds. -/
theorem actual_borel_germ_absolute (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    ∃ U : ℕ→Fourier, NormalizedBorel c U ∧ ∃ ρ : ℝ, 0<ρ ∧
      ∀ r : ℝ, 0≤r → r<ρ → Summable (fun m=>fourierL1 (U m)*r^m) := by
  obtain ⟨B,R,hB,hR,h⟩ := constructedBorel_geometric_bound c C q hC hq hc
  have hRp : 0<R := by linarith
  refine ⟨constructedBorel c,actual_normalized_borel_exists c hc3,1/R,by positivity,?_⟩
  intro r hr hrρ
  have hrR : R*r<1 := by
    have hh := (lt_div_iff₀ hRp).mp hrρ
    simpa [mul_comm] using hh
  have hgeom : Summable (fun m : ℕ=>B*(R*r)^m) := (summable_geometric_of_lt_one (by positivity) hrR).mul_left B
  apply hgeom.of_nonneg_of_le
  · intro m
    exact mul_nonneg (fourierL1_nonneg _) (by positivity)
  · intro m
    rw [mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (h m) (by positivity)

end KGActual

#print axioms KGActual.constructedBorel_envelope_step
#print axioms KGActual.constructedBorel_geometric_bound
#print axioms KGActual.actual_borel_germ_absolute
