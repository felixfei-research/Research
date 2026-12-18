import SemidiskModel
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory
open scoped ContDiff Topology

theorem polar_radius {r : ℝ} (hr : 0≤r) (θ : ℝ) :
    radius (r*Real.cos θ,r*Real.sin θ) = r := by
  unfold radius
  change Real.sqrt ((r*Real.cos θ)^2+(r*Real.sin θ)^2) = r
  rw [show (r*Real.cos θ)^2+(r*Real.sin θ)^2 =
    r^2*((Real.sin θ)^2+(Real.cos θ)^2) by ring,Real.sin_sq_add_cos_sq,mul_one,Real.sqrt_sq hr]

theorem polar_mode {r : ℝ} (hr : 0<r) (k θ : ℝ) :
    mode k (r*Real.cos θ,r*Real.sin θ) = j1 (k*r)*Real.sin θ := by
  unfold mode
  rw [polar_radius hr.le,if_neg hr.ne']
  field_simp

theorem integral_sin_sq_pi : (∫ θ in (0:ℝ)..Real.pi, (Real.sin θ)^2) = Real.pi/2 := by
  have D (θ : ℝ) : HasDerivAt (fun x => x/2-Real.sin (2*x)/4) ((Real.sin θ)^2) θ := by
    convert ((hasDerivAt_id θ).div_const (2:ℝ)).sub
      (((hasDerivAt_id θ).const_mul (2:ℝ)).sin.div_const (4:ℝ)) using 1
    simp only [id_eq,mul_one,Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => D θ)
    ((Real.continuous_sin.pow 2).intervalIntegrable _ _)]
  simp only [Real.sin_two_pi,mul_zero,Real.sin_zero,zero_div,sub_zero]

theorem radial_norm_scaled {k j : ℝ} (hk : 0<k) (hz : j1 j = 0) :
    (∫ r in (0:ℝ)..(j/k), r*(j1 (k*r))^2) = j^2*(j0 j)^2/(2*k^2) := by
  let f (x : ℝ) := x*(j1 x)^2
  have E (r : ℝ) : r*(j1 (k*r))^2 = k⁻¹*f (k*r) := by unfold f; field_simp
  simp_rw [E]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _ hk.ne']
  simp only [mul_zero,smul_eq_mul]
  rw [show k*(j/k) = j by field_simp]
  unfold f
  rw [j1_norm_at_zero hz]
  field_simp
  <;> ring

theorem sin_pos_bounded_angle {θ : ℝ} (h : θ ∈ Ioo (-Real.pi) Real.pi) :
    0 < Real.sin θ ↔ 0 < θ := by
  refine ⟨fun H => ?_, fun H => Real.sin_pos_of_pos_of_lt_pi H h.2⟩
  by_contra Q
  have Q' := le_of_not_gt Q
  rcases eq_or_lt_of_le Q' with E|E
  · simp [E] at H
  · have SH := Real.sin_pos_of_pos_of_lt_pi (show 0 < -θ by linarith)
      (show -θ < Real.pi by linarith [h.1])
    rw [Real.sin_neg] at SH
    linarith

theorem polar_domain_condition {R : ℝ} {p : Point} (hp : p ∈ polarCoord.target) :
    polarCoord.symm p ∈ domain R ↔ p ∈ Ioo 0 R ×ˢ Ioo 0 Real.pi := by
  have hr : 0 < p.1 := hp.1
  have hθ : p.2 ∈ Ioo (-Real.pi) Real.pi := hp.2
  have H : 0 < p.1*Real.sin p.2 ↔ 0 < p.2 := by
    rw [mul_pos_iff_of_pos_left hr,sin_pos_bounded_angle hθ]
  change (0 < p.1*Real.sin p.2 ∧ radius (p.1*Real.cos p.2,p.1*Real.sin p.2)<R) ↔ _
  rw [polar_radius hr.le,H]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨⟨hr,h₂⟩,⟨h₁,hθ.2⟩⟩
  · intro h
    exact ⟨h.2.1,h.1.2⟩

theorem domain_measurable (R : ℝ) : MeasurableSet (domain R) := by
  have H : Continuous radius := by unfold radius; fun_prop
  exact (isOpen_lt continuous_const continuous_snd).measurableSet.inter
    (isOpen_lt H continuous_const).measurableSet

theorem mode_normCart_eq_polar {k R : ℝ} (hR : 0≤R) :
    (∫ z in domain R, (mode k z)^2) =
      (∫ r in (0:ℝ)..R, r*(j1 (k*r))^2) * (∫ θ in (0:ℝ)..Real.pi, (Real.sin θ)^2) := by
  classical
  have C : (Ioo (0:ℝ) R ×ˢ Ioo (0:ℝ) Real.pi) ⊆ polarCoord.target :=
    fun p hp => ⟨hp.1.1,⟨(neg_lt_zero.mpr Real.pi_pos).trans hp.2.1,hp.2.2⟩⟩
  let F := (domain R).indicator (fun z => (mode k z)^2)
  have L := integral_comp_polarCoord_symm F
  rw [integral_indicator (domain_measurable R)] at L
  rw [← L]
  let S := Ioo (0:ℝ) R ×ˢ Ioo (0:ℝ) Real.pi
  have HS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  let G (p : Point) := (p.1*(j1 (k*p.1))^2)*(Real.sin p.2)^2
  have EQ : (∫ p in polarCoord.target, p.1 • F (polarCoord.symm p)) =
      ∫ p in polarCoord.target, S.indicator G p := by
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    have hpr : 0 < p.1 := hp.1
    by_cases hS : p ∈ S
    · rw [indicator_of_mem hS]
      dsimp only [F]
      rw [indicator_of_mem ((polar_domain_condition hp).mpr hS)]
      change p.1 * (mode k (p.1*Real.cos p.2,p.1*Real.sin p.2))^2 = _
      rw [polar_mode hpr]
      unfold G
      ring
    · rw [indicator_of_notMem hS]
      dsimp only [F]
      rw [indicator_of_notMem (fun hz => hS ((polar_domain_condition hp).mp hz))]
      simp
  rw [EQ,integral_indicator HS, Measure.restrict_restrict HS, inter_eq_left.mpr C]
  change (∫ p in S, G p ∂(volume.prod volume)) = _
  rw [show (∫ p in S, G p ∂(volume.prod volume)) =
      (∫ r in Ioo 0 R, r * (j1 (k*r))^2) * (∫ θ in Ioo 0 Real.pi, (Real.sin θ)^2) from
        setIntegral_prod_mul (μ:=volume) (ν:=volume) (fun r : ℝ => r*(j1 (k*r))^2)
          (fun θ : ℝ => (Real.sin θ)^2) (Ioo 0 R) (Ioo 0 Real.pi)]
  rw [intervalIntegral.integral_of_le hR,intervalIntegral.integral_of_le Real.pi_pos.le,
      ← restrict_Ioo_eq_restrict_Ioc, ← restrict_Ioo_eq_restrict_Ioc]

theorem norm_model_exact {k j : ℝ} (hk : 0<k) (hj : 0<j) (hz : j1 j=0) :
    (∫ z in domain (j/k), (mode k z)^2) = (normFactor k j)^2 := by
  rw [mode_normCart_eq_polar (div_nonneg hj.le hk.le),radial_norm_scaled hk hz,integral_sin_sq_pi]
  unfold normFactor
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt Real.pi_pos.le,sq_abs]
  field_simp
  <;> ring

#print axioms norm_model_exact
