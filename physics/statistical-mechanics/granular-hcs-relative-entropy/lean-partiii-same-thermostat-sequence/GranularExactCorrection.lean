import GranularExplicitTails
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace GranularLocal

lemma physical_tail_smooth {φ : ℝ→ℝ} (hφ : ShellBump φ)
    {lam R : ℝ} (hR : 1≤R) {b : Vel→ℝ} (hb : ContDiff ℝ (↑(⊤:ℕ∞)) b) :
    ContDiff ℝ (↑(⊤:ℕ∞)) (actualPartIIITail φ b lam R) :=
  (hot_shell_smooth hφ hR lam).add (filler_smooth lam hR hb)

lemma physical_tail_support {φ : ℝ→ℝ} (hφ : ShellBump φ)
    {lam R : ℝ} (hR : 1≤R) {b : Vel→ℝ} (hb : ∀ x : Vel,3≤‖x‖→b x=0)
    {v : Vel} (hv : v∉closedBall 0 (3*R)) : actualPartIIITail φ b lam R v=0 := by
  simp [actualPartIIITail,hot_shell_support hφ hR lam hv,filler_support lam hR hb hv]

lemma physical_tail_moment_decay {φ : ℝ→ℝ} (hφ : ShellBump φ) (u : UnitSphere)
    {lam : ℝ} (hlam : 0<lam) {b : Vel→ℝ} (hb : ContDiff ℝ (↑(⊤:ℕ∞)) b)
    (hbz : ∀ x : Vel,3≤‖x‖→b x=0) (j : ℕ) :
    ∃ C≥0,∀ R≥1, |moment j (actualPartIIITail φ b lam R)|≤C*R^(j+3)*Real.exp (-lam*R) := by
  obtain ⟨B,hB,hB'⟩ := physical_tail_jet_decay hφ u hlam hb hbz 0
  let V := (volume : Measure Vel).real (closedBall (0:Vel) 1)
  have hV : 0≤V := ENNReal.toReal_nonneg
  refine ⟨(3:ℝ)^(j+3)*B*V,by positivity,?_⟩
  intro R hR
  have hR0 := zero_le_one.trans hR
  let P := actualPartIIITail φ b lam R
  have hz (x : Vel) (hx : x∉closedBall (0:Vel) (3*R)) : P x=0 := physical_tail_support hφ hR hbz hx
  have hC := (physical_tail_smooth hφ (lam:=lam) hR hb).continuous
  unfold moment
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hp : ∀ x : Vel, ‖P x*‖x‖^j‖≤B*Real.exp (-lam*R)*(3*R)^j := by
    intro x
    by_cases hx : x∈closedBall (0:Vel) (3*R)
    · rw [mem_closedBall_zero_iff] at hx
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤‖x‖^j)]
      exact mul_le_mul
        (by simpa only [P,norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one] using hB' R hR x)
        (pow_le_pow_left₀ (norm_nonneg _) hx j) (by positivity) (by positivity)
    · rw [hz x hx,zero_mul,norm_zero]; positivity
  have hi := integral_closedBall_upper (mul_nonneg (show 0≤(3:ℝ) by norm_num) hR0)
    (hC.mul (continuous_norm.pow j)).norm (fun x hx=>by change ‖P x*‖x‖^j‖=0; simp [hz x hx]) hp
  exact hi.trans_eq (by dsimp [V]; rw [pow_add,pow_add,mul_pow]; ring)

noncomputable def partIIICoeff1 (ρ₀ ρ₁ P : Vel→ℝ) : ℝ :=
  (moment 0 P*moment 2 ρ₀-moment 2 P)/(moment 2 ρ₁-moment 2 ρ₀)
noncomputable def partIIICoeff0 (ρ₀ ρ₁ P : Vel→ℝ) : ℝ :=
  -moment 0 P-partIIICoeff1 ρ₀ ρ₁ P

lemma corrected_background_explicit {g ρ₀ ρ₁ P : Vel→ℝ} (hm : moment 0 P≠0) :
    correctedBackground g ρ₀ ρ₁ P= g +
      (partIIICoeff0 ρ₀ ρ₁ P • ρ₀ + partIIICoeff1 ρ₀ ρ₁ P • ρ₁) := by
  have hh : γ₁ ρ₀ ρ₁ ((moment 0 P)⁻¹ • P) 1 (moment 0 P)=partIIICoeff1 ρ₀ ρ₁ P := by
    unfold γ₁ compensationOne partIIICoeff1
    rw [one_pow,one_pow,div_one,one_mul,moment_smul]
    have hc : -moment 0 P*((moment 0 P)⁻¹*moment 2 P-moment 2 ρ₀)=
        moment 0 P*moment 2 ρ₀-moment 2 P := by field_simp [hm]; ring
    rw [hc]
  unfold correctedBackground
  dsimp only
  have hh₀ : γ₀ ρ₀ ρ₁ ((moment 0 P)⁻¹ • P) 1 (moment 0 P)=partIIICoeff0 ρ₀ ρ₁ P := by
    unfold γ₀ compensationZero partIIICoeff0
    rw [one_pow,div_one,one_pow,one_mul]
    congr 1
    simpa [γ₁] using hh
  rw [hh,hh₀]
  exact add_assoc _ _ _

lemma physical_coeff_decay {φ : ℝ→ℝ} (hφ : ShellBump φ) (u : UnitSphere)
    {lam : ℝ} (hlam : 0<lam) {b : Vel→ℝ} (hb : ContDiff ℝ (↑(⊤:ℕ∞)) b)
    (hbz : ∀ x : Vel,3≤‖x‖→b x=0) {ρ₀ ρ₁ : Vel→ℝ}
    (hd : moment 2 ρ₀<moment 2 ρ₁) :
    ∃ C≥0,∀ R≥1,
      |partIIICoeff0 ρ₀ ρ₁ (actualPartIIITail φ b lam R)|+
      |partIIICoeff1 ρ₀ ρ₁ (actualPartIIITail φ b lam R)|≤C*R^5*Real.exp (-lam*R) := by
  obtain ⟨B₀,hB₀,h₀⟩ := physical_tail_moment_decay hφ u hlam hb hbz 0
  obtain ⟨B₂,hB₂,h₂⟩ := physical_tail_moment_decay hφ u hlam hb hbz 2
  let d := moment 2 ρ₁-moment 2 ρ₀
  have hd' : 0<d := sub_pos.mpr hd
  let A := (B₀*|moment 2 ρ₀|+B₂)/d
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨B₀+2*A,by positivity,?_⟩
  intro R hR
  let P := actualPartIIITail φ b lam R
  let S := R^5*Real.exp (-lam*R)
  have hS : 0≤S := by dsimp [S]; positivity
  have hm₀ : |moment 0 P|≤B₀*S := (h₀ R hR).trans (by
    dsimp [S]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by norm_num)) (Real.exp_nonneg _)) hB₀)
  have hm₂ : |moment 2 P|≤B₂*S := by simpa only [S,mul_assoc] using h₂ R hR
  have h1 : |partIIICoeff1 ρ₀ ρ₁ P|≤A*S := by
    unfold partIIICoeff1
    rw [abs_div,abs_of_pos hd']
    apply (div_le_iff₀ hd').2
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have hB := add_le_add (mul_le_mul_of_nonneg_right hm₀ (abs_nonneg (moment 2 ρ₀))) hm₂
    refine hB.trans_eq ?_
    dsimp [A]
    field_simp [hd'.ne']
  have h0 : |partIIICoeff0 ρ₀ ρ₁ P|≤(B₀+A)*S := by
    unfold partIIICoeff0
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    exact (add_le_add hm₀ h1).trans_eq (by ring)
  simpa only [S,mul_assoc] using (add_le_add h0 h1).trans_eq (show (B₀+A)*S+A*S=(B₀+2*A)*S by ring)
end GranularLocal
