/-
Actual three-dimensional saturation-edge contradiction and the finite
mass-shell vacuum-weight bound. The uncut scalar pull-through, physical
number-domain bound, and common Fock cone positivity are inputs here.
-/
import FroehlichMassEdgeActualScalarPoleEstimate
import Mathlib.Data.Real.Sqrt

open Filter MeasureTheory
open scoped InnerProductSpace

noncomputable section
namespace FroehlichMassEdge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem physical_gain_on_residual_ball
    (α : ℝ) (P q : Momentum) (ρ M : ℝ)
    (hsmall : ‖q‖ < ρ) (hP : ρ ≤ ‖P‖) (hM : ‖P‖+ρ ≤ M) :
    formFactorFloor α M ≤ uncutFormFactor α (P-q) := by
  have hk : P-q ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    rw [he] at hP
    exact (not_lt_of_ge hP) hsmall
  have hU : ‖P-q‖ ≤ M :=
    (norm_sub_le P q).trans ((add_le_add_left hsmall.le ‖P‖).trans hM)
  exact actual_uncut_local_form_factor_floor (α := α) (M := M) (P-q) hk hU

/-- An actual normalized candidate at the essential bottom cannot have
both the uncut scalar identity and finite integrated annihilation mass. -/
theorem actual_saturation_edge_no_number_domain_vector
    (α : ℝ) (hα : 0 < α) (P : Momentum) (E : Momentum → ℝ)
    (ρ C m : ℝ) (hρ : 0 < ρ) (hP : ρ ≤ ‖P‖) (hC : 0 < C) (hm : 0 < m)
    (ψ : Momentum → H) (Φ : H)
    (hN : ∀ q, ‖q‖ < ρ → ‖ψ q‖ = 1)
    (hE : ∀ q, ‖q‖ < ρ → 0 ≤ E q-E 0 ∧ E q-E 0 ≤ C*‖q‖^2)
    (hOverlap : ∀ q, ‖q‖ < ρ → m ≤ ‖⟪ψ q,Φ⟫_ℂ‖) :
    ¬ ∃ A : Momentum → H, Integrable (fun q : Momentum => ‖A q‖^2) ∧
      ScalarPullThrough α P E (E 0+1) ρ ψ A Φ := by
  rintro ⟨A,hIA,hPull⟩
  let M := ‖P‖+ρ
  let g := formFactorFloor α M
  let I : ℝ := ∫ q, ‖A q‖^2
  let c := (g*m/(4*C))^2*shellUnitMass
  have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg _) hρ
  have hg : 0 < g := form_factor_floor_pos hα hM
  have hI : 0 ≤ I := integral_nonneg fun q => sq_nonneg _
  have hcp : 0 < c := mul_pos (pow_pos (div_pos (mul_pos hg hm) (by positivity)) _) positive_shell_unit_mass
  let r := min (ρ/2) (c/(I+1))
  have hden : 0 < I+1 := by linarith
  have hr : 0 < r := lt_min_iff.2 ⟨by linarith, div_pos hcp hden⟩
  have hrρ : 2*r ≤ ρ := by
    have h : r ≤ ρ/2 := min_le_left _ _
    linarith
  have hDecl (q : Momentum) (hq : q ∈ shell r) :
      ‖ψ q‖ = 1 ∧ 0 ≤ E q+1-(E 0+1) ∧ E q+1-(E 0+1) ≤ 4*C*r^2 ∧
        g ≤ uncutFormFactor α (P-q) ∧ m ≤ ‖⟪ψ q,Φ⟫_ℂ‖ := by
    have hb := ((mem_shell r q).1 hq).2
    have hs := hb.trans_le hrρ
    have hc₁ := (hE q hs).1
    have hc₂ := (hE q hs).2
    have hsq : C*‖q‖^2 ≤ C*(2*r)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb.le 2) hC.le
    refine ⟨hN q hs,by linarith only [hc₁],by nlinarith only [hc₂,hsq],?_,hOverlap q hs⟩
    exact physical_gain_on_residual_ball α P q ρ M hs hP (le_refl _)
  have hMass := actual_pull_through_shell_mass α P E (E 0+1) ρ r g m (4*C*r^2)
    ψ A Φ hr hrρ hg.le hm.le (by positivity) hIA hPull hDecl
  have hScale : (g*m/(4*C*r^2))^2*r^3*shellUnitMass = c/r := by
    dsimp only [c]
    field_simp [hC.ne',hr.ne'] <;> ring
  rw [hScale] at hMass
  have hUpper : c/r ≤ I := hMass
  have hSmall : r ≤ c/(I+1) := min_le_right _ _
  have hLower : I+1 ≤ c/r := (le_div_iff₀ hr).2 (by
    rw [mul_comm]
    exact (le_div_iff₀ hden).1 hSmall)
  linarith

/-- Strict overlap at the residual ground vector and norm continuity
supply the uniform positive floor, after shrinking the physical ball. -/
theorem actual_saturation_edge_from_continuous_residual_ground
    (α : ℝ) (hα : 0 < α) (P : Momentum) (hP : P ≠ 0) (E : Momentum → ℝ)
    (ρ C : ℝ) (hρ : 0 < ρ) (hC : 0 < C)
    (ψ : Momentum → H) (Φ : H) (hΦ : ‖Φ‖ = 1)
    (hNorm : ∀ q, ‖q‖ < ρ → ‖ψ q‖ = 1) (hψ : ContinuousAt ψ 0)
    (hE : ∀ q, ‖q‖ < ρ → 0 ≤ E q-E 0 ∧ E q-E 0 ≤ C*‖q‖^2)
    (hOverlap : 0 < ‖⟪ψ 0,Φ⟫_ℂ‖) :
    ¬ ∃ A : Momentum → H, Integrable (fun q : Momentum => ‖A q‖^2) ∧
      ScalarPullThrough α P E (E 0+1) ρ ψ A Φ := by
  let m := ‖⟪ψ 0,Φ⟫_ℂ‖/2
  have hm : 0 < m := div_pos hOverlap (by norm_num)
  obtain ⟨d,hd,hCψ⟩ := (Metric.continuousAt_iff.1 hψ) m hm
  let d' := min ρ (min d ‖P‖)
  have hd' : 0 < d' := lt_min_iff.2 ⟨hρ,lt_min_iff.2 ⟨hd,norm_pos_iff.2 hP⟩⟩
  have hDρ : d' ≤ ρ := min_le_left _ _
  have hDd : d' ≤ d := (min_le_right ρ _).trans (min_le_left _ _)
  have hDP : d' ≤ ‖P‖ := (min_le_right ρ _).trans (min_le_right _ _)
  have hLocal (q : Momentum) (hq : ‖q‖ < d') : m ≤ ‖⟪ψ q,Φ⟫_ℂ‖ := by
    have hDC : dist q (0:Momentum) < d := by simpa only [dist_zero_right] using hq.trans_le hDd
    have h := hCψ hDC
    rw [dist_eq_norm] at h
    have hO := norm_overlap_change (ψ 0) (ψ q) Φ hΦ
    rw [norm_sub_rev] at hO
    dsimp only [m] at h ⊢
    linarith only [h,hO]
  rintro ⟨A,hI,hPull⟩
  apply actual_saturation_edge_no_number_domain_vector α hα P E d' C m hd' hDP hC hm ψ Φ
    (fun q hq => hNorm q (hq.trans_le hDρ)) (fun q hq => hE q (hq.trans_le hDρ)) hLocal
  refine ⟨A,hI,?_⟩
  exact hPull.mono fun _ hq hh => hq (hh.trans_le hDρ)

/-- The quantitative vacuum-pole estimate at the original exponent.
The lower bound on the common-cone overlap is a Fock positivity input.
Neither a lower pole-weight estimate nor a second-order edge law is used. -/
theorem actual_subthreshold_vacuum_weight_upper
    (α : ℝ) (hα : 0 < α) (P : Momentum) (E : Momentum → ℝ) (e ρ M C L N : ℝ)
    (hρ : 0 < ρ) (hP : ρ ≤ ‖P‖) (hM : ‖P‖+ρ ≤ M) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hδ : 0 < E 0+1-e) (hδ1 : E 0+1-e ≤ 1) (hδρ : 2*Real.sqrt (E 0+1-e) ≤ ρ)
    (ψ A : Momentum → H) (Φ Ω : H)
    (hΦ : ‖Φ‖ = 1)
    (hNorm : ∀ q, ‖q‖ < ρ → ‖ψ q‖ = 1)
    (hLip : ∀ q, ‖q‖ < ρ → ‖ψ q-ψ 0‖ ≤ L*‖q‖)
    (hE : ∀ q, ‖q‖ < ρ → 0 ≤ E q-E 0 ∧ E q-E 0 ≤ C*‖q‖^2)
    (hVac : 0 < ‖⟪Ω,ψ 0⟫_ℂ‖)
    (hCone : ‖⟪Ω,ψ 0⟫_ℂ‖*‖⟪Ω,Φ⟫_ℂ‖ ≤ ‖⟪ψ 0,Φ⟫_ℂ‖)
    (hI : Integrable (fun q : Momentum => ‖A q‖^2))
    (hMass : (∫ q, ‖A q‖^2) ≤ N)
    (hPull : ScalarPullThrough α P E e ρ ψ A Φ) :
    ‖⟪Ω,Φ⟫_ℂ‖^2 ≤
      ((16*L^2+4*N*(1+4*C)^2/((formFactorFloor α M)^2*shellUnitMass))/
        ‖⟪Ω,ψ 0⟫_ℂ‖^2)*Real.sqrt (E 0+1-e) := by
  let δ := E 0+1-e
  let r := Real.sqrt δ
  let g := formFactorFloor α M
  let K := 1+4*C
  let m := ‖⟪ψ 0,Φ⟫_ℂ‖
  let v := ‖⟪Ω,ψ 0⟫_ℂ‖
  let c := 4*N*K^2/(g^2*shellUnitMass)
  have hr : 0 < r := Real.sqrt_pos.2 hδ
  have hrSq : r^2 = δ := Real.sq_sqrt hδ.le
  have hM' : 0 < M := (add_pos_of_nonneg_of_pos (norm_nonneg P) hρ).trans_le hM
  have hg : 0 < g := form_factor_floor_pos hα hM'
  have hK : 0 < K := by dsimp only [K]; linarith
  have hc : 0 ≤ c := by
    dsimp only [c]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hN) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) positive_shell_unit_mass.le)
  have hm : 0 ≤ m := norm_nonneg _
  have hV : 0 < v := hVac
  have hTarget : m^2 ≤ (16*L^2+c)*r := by
    by_cases hlarge : 4*L*r ≤ m
    · have hDecl (q : Momentum) (hq : q ∈ shell r) :
          ‖ψ q‖ = 1 ∧ 0 ≤ E q+1-e ∧ E q+1-e ≤ K*δ ∧
            g ≤ uncutFormFactor α (P-q) ∧ m/2 ≤ ‖⟪ψ q,Φ⟫_ℂ‖ := by
        have hb := ((mem_shell r q).1 hq).2
        have hs := hb.trans_le hδρ
        have he₁ := (hE q hs).1
        have he₂ := (hE q hs).2
        have hp : C*‖q‖^2 ≤ C*(2*r)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb.le 2) hC
        have hUpper : E q-E 0 ≤ 4*C*δ :=
          he₂.trans (hp.trans_eq (by rw [show (2*r)^2 = 4*r^2 by ring,hrSq]; ring))
        have hGap : E q+1-e = δ+(E q-E 0) := by dsimp only [δ]; ring
        have hDen : E q+1-e ≤ K*δ := by
          rw [hGap]
          dsimp only [K]
          nlinarith only [hUpper]
        have hDen0 : 0 ≤ E q+1-e := by linarith only [he₁,hδ]
        have hO := norm_overlap_change (ψ 0) (ψ q) Φ hΦ
        have hLip' := hLip q hs
        rw [norm_sub_rev] at hO
        have hLB := mul_le_mul_of_nonneg_left hb.le hL
        refine ⟨hNorm q hs,hDen0,hDen,physical_gain_on_residual_ball α P q ρ M hs hP hM,?_⟩
        dsimp only [m] at hlarge ⊢
        linarith only [hO,hLip',hLB,hlarge]
      have hB := (actual_pull_through_shell_mass α P E e ρ r g (m/2) (K*δ) ψ A Φ
        hr hδρ hg.le (div_nonneg hm (by norm_num)) (mul_pos hK hδ) hI hPull hDecl).trans hMass
      have hNormMass : (g*(m/2)/(K*δ))^2*r^3*shellUnitMass =
          (g^2*m^2*shellUnitMass)/(4*K^2*r) := by
        rw [← hrSq]
        field_simp [hr.ne',hK.ne'] <;> ring
      rw [hNormMass] at hB
      have hquad := (div_le_iff₀ (show 0 < 4*K^2*r by positivity)).1 hB
      have hCpos : 0 < g^2*shellUnitMass := mul_pos (pow_pos hg 2) positive_shell_unit_mass
      have hMain : m^2 ≤ c*r := by
        calc
          _ = (g^2*m^2*shellUnitMass)/(g^2*shellUnitMass) := by
            field_simp [hg.ne',positive_shell_unit_mass.ne'] <;> ring
          _ ≤ (N*(4*K^2*r))/(g^2*shellUnitMass) :=
            div_le_div_of_nonneg_right hquad hCpos.le
          _ = _ := by dsimp only [c]; ring
      exact hMain.trans (mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg L]) hr.le)
    · have hsmall := (not_le.1 hlarge).le
      have hsq : m^2 ≤ (4*L*r)^2 := pow_le_pow_left₀ hm hsmall 2
      have hR1 : r ≤ 1 := Real.sqrt_le_one.2 hδ1
      have hrLe : r^2 ≤ r := by
        have hx := mul_nonneg hr.le (sub_nonneg.2 hR1)
        nlinarith only [hx]
      calc
        _ ≤ 16*L^2*r^2 := hsq.trans_eq (by ring)
        _ ≤ 16*L^2*r := mul_le_mul_of_nonneg_left hrLe (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hc]) hr.le
  have hW : v^2*‖⟪Ω,Φ⟫_ℂ‖^2 ≤ m^2 := by
    simpa only [mul_pow] using
      pow_le_pow_left₀ (mul_nonneg hV.le (norm_nonneg _)) hCone 2
  calc
    _ ≤ m^2/v^2 := (le_div_iff₀ (pow_pos hV 2)).2 (by simpa only [mul_comm] using hW)
    _ ≤ ((16*L^2+c)*r)/v^2 := div_le_div_of_nonneg_right hTarget (sq_nonneg v)
    _ = _ := by dsimp only [c,K,g,v,δ,r]; ring

end FroehlichMassEdge

#print axioms FroehlichMassEdge.actual_saturation_edge_no_number_domain_vector
#print axioms FroehlichMassEdge.actual_saturation_edge_from_continuous_residual_ground
#print axioms FroehlichMassEdge.actual_subthreshold_vacuum_weight_upper
