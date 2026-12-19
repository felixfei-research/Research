import GranularExactCorrection
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace GranularLocal

structure SmoothCoreBump (ρ : Vel→ℝ) where
  smooth : ContDiff ℝ (↑(⊤:ℕ∞)) ρ
  radius : ℝ
  radius_nonneg : 0≤radius
  outside : ∀ v∉closedBall (0:Vel) radius, ρ v=0

lemma SmoothCoreBump.jet_bound {ρ : Vel→ℝ} (h : SmoothCoreBump ρ) (n : ℕ) :
    ∃ C≥0,∀ x,‖iteratedFDeriv ℝ n ρ x‖≤C := by
  obtain ⟨C,hC,hCn⟩ := compact_jet_bounds h.smooth (isCompact_closedBall (0:Vel) h.radius) n
  refine ⟨C,zero_le_one.trans hC,fun x=>?_⟩
  by_cases hx : x∈closedBall (0:Vel) h.radius
  · exact hCn _ le_rfl _ hx
  · rw [jet_zero_outside isClosed_closedBall h.outside hx,norm_zero]
    exact zero_le_one.trans hC

noncomputable def physicalPartIIIDifference (φ : ℝ→ℝ) (b ρ₀ ρ₁ : Vel→ℝ) (lam R : ℝ) : Vel→ℝ :=
  let P := actualPartIIITail φ b lam R
  (partIIICoeff0 ρ₀ ρ₁ P • ρ₀ + partIIICoeff1 ρ₀ ρ₁ P • ρ₁)+P

noncomputable def physicalPartIIIInitial (g : Vel→ℝ) (φ : ℝ→ℝ) (b ρ₀ ρ₁ : Vel→ℝ) (lam R : ℝ) :
    Vel→ℝ := g+physicalPartIIIDifference φ b ρ₀ ρ₁ lam R

lemma physical_partIII_diff_smooth {φ : ℝ→ℝ} (hφ : ShellBump φ)
    {lam R : ℝ} (hR : 1≤R) {b ρ₀ ρ₁ : Vel→ℝ} (hb : ContDiff ℝ (↑(⊤:ℕ∞)) b)
    (h₀ : SmoothCoreBump ρ₀) (h₁ : SmoothCoreBump ρ₁) :
    ContDiff ℝ (↑(⊤:ℕ∞)) (physicalPartIIIDifference φ b ρ₀ ρ₁ lam R) :=
  ((contDiff_const.smul h₀.smooth).add (contDiff_const.smul h₁.smooth)).add
    (physical_tail_smooth hφ hR hb)

lemma physical_partIII_diff_support {φ : ℝ→ℝ} (hφ : ShellBump φ)
    {lam R : ℝ} (hR : 1≤R) {b ρ₀ ρ₁ : Vel→ℝ} (hb : ∀ x : Vel,3≤‖x‖→b x=0)
    (h₀ : SmoothCoreBump ρ₀) (h₁ : SmoothCoreBump ρ₁) :
    ∀ v∉closedBall (0:Vel) (max 3 (max h₀.radius h₁.radius)*R),
      physicalPartIIIDifference φ b ρ₀ ρ₁ lam R v=0 := by
  let A := max 3 (max h₀.radius h₁.radius)
  intro v hv
  have hR0 := zero_le_one.trans hR
  have hL : 3*R≤A*R := mul_le_mul_of_nonneg_right (le_max_left _ _) hR0
  have hA0 : 0≤A := (by norm_num : 0≤(3:ℝ)).trans (le_max_left _ _)
  have hB : A≤A*R := le_mul_of_one_le_right hA0 hR
  have h0 : h₀.radius≤A*R := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have h1 : h₁.radius≤A*R := ((le_max_right _ _).trans (le_max_right _ _)).trans hB
  simp [physicalPartIIIDifference,h₀.outside v (fun hv'=>hv (closedBall_subset_closedBall h0 hv')),
    h₁.outside v (fun hv'=>hv (closedBall_subset_closedBall h1 hv')),
    physical_tail_support hφ hR hb (fun hv'=>hv (closedBall_subset_closedBall hL hv'))]

lemma physical_partIII_diff_jet_decay {φ : ℝ→ℝ} (hφ : ShellBump φ) (u : UnitSphere)
    {lam : ℝ} (hlam : 0<lam) {b ρ₀ ρ₁ : Vel→ℝ} (hb : ContDiff ℝ (↑(⊤:ℕ∞)) b)
    (hbz : ∀ x : Vel,3≤‖x‖→b x=0) (h₀ : SmoothCoreBump ρ₀) (h₁ : SmoothCoreBump ρ₁)
    (hd : moment 2 ρ₀<moment 2 ρ₁) (n : ℕ) :
    ∃ C≥0,∀ R≥1,∀ x,‖iteratedFDeriv ℝ n (physicalPartIIIDifference φ b ρ₀ ρ₁ lam R) x‖≤
      C*R^(max n 5)*Real.exp (-lam*R) := by
  obtain ⟨B,hB,hBc⟩ := physical_coeff_decay hφ u hlam hb hbz hd
  obtain ⟨C,hC,hCt⟩ := physical_tail_jet_decay hφ u hlam hb hbz n
  obtain ⟨D₀,hD₀,hD₀x⟩ := h₀.jet_bound n
  obtain ⟨D₁,hD₁,hD₁x⟩ := h₁.jet_bound n
  let D := max D₀ D₁
  have hD : 0≤D := hD₀.trans (le_max_left _ _)
  refine ⟨D*B+C,by positivity,?_⟩
  intro R hR x
  let P := actualPartIIITail φ b lam R
  let c₀ := partIIICoeff0 ρ₀ ρ₁ P
  let c₁ := partIIICoeff1 ρ₀ ρ₁ P
  have hn : (↑(n:ℕ∞):WithTop ℕ∞)≤(↑(⊤:ℕ∞):WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hsm₀ := h₀.smooth.of_le hn
  have hsm₁ := h₁.smooth.of_le hn
  have hsmP := (physical_tail_smooth hφ (lam:=lam) hR hb).of_le hn
  have hsmC : ContDiff ℝ (↑n) (c₀ • ρ₀ + c₁ • ρ₁) :=
    (contDiff_const.smul hsm₀).add (contDiff_const.smul hsm₁)
  change ‖iteratedFDeriv ℝ n ((c₀ • ρ₀+c₁ • ρ₁)+P) x‖≤_
  have hsm0 : ContDiff ℝ (↑n) (c₀ • ρ₀) := contDiff_const.smul hsm₀
  have hsm1 : ContDiff ℝ (↑n) (c₁ • ρ₁) := contDiff_const.smul hsm₁
  rw [iteratedFDeriv_add_apply hsmC.contDiffAt hsmP.contDiffAt,
      iteratedFDeriv_add_apply hsm0.contDiffAt hsm1.contDiffAt,
      iteratedFDeriv_const_smul_apply hsm₀.contDiffAt,iteratedFDeriv_const_smul_apply hsm₁.contDiffAt]
  have haux₀ : ‖c₀ • iteratedFDeriv ℝ n ρ₀ x‖≤ |c₀| *D := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hD₀x x).trans (le_max_left _ _)) (abs_nonneg _)
  have haux₁ : ‖c₁ • iteratedFDeriv ℝ n ρ₁ x‖≤ |c₁| *D := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hD₁x x).trans (le_max_right _ _)) (abs_nonneg _)
  have haux : |c₀| *D+ |c₁| *D≤D*B*R^5*Real.exp (-lam*R) := by
    have hx := mul_le_mul_of_nonneg_left (hBc R hR) hD
    change D*(|c₀|+ |c₁|)≤_ at hx
    linarith only [hx]
  calc
    _ ≤ (|c₀| *D+ |c₁| *D)+(C*R^n*Real.exp (-lam*R)) :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add haux₀ haux₁)) (hCt R hR x))
    _ ≤ _ := by
      rw [add_mul,mul_assoc,add_mul]
      exact add_le_add
        (haux.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hR (le_max_right _ _)) (by positivity)) (Real.exp_nonneg _)))
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hR (le_max_left n 5)) (Real.exp_nonneg (-lam*R))) hC).trans_eq (by ring))

noncomputable def strongSobolevSize (k : ℕ) (f : Vel→ℝ) :=
  Real.sqrt (∑ n ∈ Finset.range (k+1), jetEnergy n f)

theorem actual_partIII_spatial_proximity {φ : ℝ→ℝ} (hφ : ShellBump φ) (u : UnitSphere)
    {lam : ℝ} (hlam : 0<lam) {b ρ₀ ρ₁ : Vel→ℝ} (hb : ContDiff ℝ (↑(⊤:ℕ∞)) b)
    (hbz : ∀ x : Vel,3≤‖x‖→b x=0) (h₀ : SmoothCoreBump ρ₀) (h₁ : SmoothCoreBump ρ₁)
    (hd : moment 2 ρ₀<moment 2 ρ₁) :
    ∃ s>0,
      Tendsto (fun R=>weightedExpDifference s (physicalPartIIIDifference φ b ρ₀ ρ₁ lam R)) atTop (𝓝 0) ∧
      (∀ k, Tendsto (fun R=>strongSobolevSize k (physicalPartIIIDifference φ b ρ₀ ρ₁ lam R)) atTop (𝓝 0)) := by
  let A := max 3 (max h₀.radius h₁.radius)
  have hA : 0<A := (by norm_num : 0<(3:ℝ)).trans_le (le_max_left _ _)
  let s := lam/(2*A)
  have hs : 0<s := by dsimp [s]; positivity
  have hbnd : s*A<lam := by
    have he : s*A=lam/2 := by dsimp [s]; field_simp
    rw [he]; linarith
  obtain ⟨hL,hJ⟩ := eventually_small_exp_and_jets
    (physicalPartIIIDifference φ b ρ₀ ρ₁ lam) hA hlam
    (fun R hR=>⟨physical_partIII_diff_smooth hφ hR hb h₀ h₁,physical_partIII_diff_support hφ hR hbz h₀ h₁⟩)
    (fun n=>by
      obtain ⟨C,hC,hCt⟩ := physical_partIII_diff_jet_decay hφ u hlam hb hbz h₀ h₁ hd n
      exact ⟨C,hC,max n 5,hCt⟩)
  refine ⟨s,hs,hL s hs.le hbnd,?_⟩
  intro k
  have hsum : Tendsto (fun R=>∑ n ∈ Finset.range (k+1), jetEnergy n (physicalPartIIIDifference φ b ρ₀ ρ₁ lam R))
      atTop (𝓝 (∑ _n ∈ Finset.range (k+1), (0:ℝ))) := tendsto_finset_sum _ (fun i _=>hJ i)
  simpa [strongSobolevSize] using hsum.sqrt
end GranularLocal
