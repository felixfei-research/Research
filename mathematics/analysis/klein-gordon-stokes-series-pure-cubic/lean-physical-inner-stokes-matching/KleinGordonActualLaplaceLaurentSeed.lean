import KleinGordonActualCausalLaplace

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

noncomputable def leadWiener : Wiener := toWiener leadFourier

theorem actual_borel_seed_quadratic_remainder (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    ∃ δ L : ℝ,0<δ ∧ 0≤L ∧ ∀ z : ℂ,‖z‖<δ→
      ‖diskExtendedBorel c C q hc3 hC hq hc z-leadWiener‖≤L*‖z‖^2 := by
  obtain ⟨_,hr,hg⟩ := actual_wiener_holomorphic_germ c C q hc3 hC hq hc
  obtain ⟨r,hr0,hrlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  obtain ⟨L,hL⟩ := hg.image_sub_sub_deriv_le hrlt
  have hEv := diskExtendedBorel_germ_overlap c C q hc3 hC hq hc
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.1 hEv
  let δ := min ε (r:ℝ)
  have hrpos : 0<(r:ℝ) := by exact_mod_cast hr0
  have hδ : 0<δ := lt_min hε hrpos
  have hzero : (actualWienerSeries c).sum 0=leadWiener := by
    rw [←hg.coeff_zero (fun _=>0),actualWienerSeries,ContinuousMultilinearMap.mkPiRing_apply,
      constructedBorel_zero]
    simp [leadWiener]
  have hone (z : ℂ) : actualWienerSeries c 1 (fun _=>z)=0 := by
    rw [actualWienerSeries_monomial,constructedBorel_one,toWiener_zero,smul_zero]
  refine ⟨δ,max L 0,hδ,le_max_right _ _,?_⟩
  intro z hz
  have hzε : z∈Metric.ball (0:ℂ) ε := by rw [Metric.mem_ball,dist_zero_right];exact hz.trans_le (min_le_left _ _)
  have hzr : z∈EMetric.ball (0:ℂ) (r:ℝ≥0∞) := by
    rw [EMetric.mem_ball,edist_dist,dist_zero_right,←ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hrpos).2 (hz.trans_le (min_le_right _ _))
  have hzR : ‖z‖<(r:ℝ) := hz.trans_le (min_le_right _ _)
  have hz0 : (0:ℂ)∈EMetric.ball 0 (r:ℝ≥0∞) := by simpa using hr0
  have h := hL z hzr 0 hz0
  simp only [hzero,sub_zero,hone,norm_zero,max_eq_left (norm_nonneg _)] at h
  have hzE := hεsub hzε
  rw [hzE]
  exact h.trans (by rw [pow_two]; nlinarith [mul_nonneg (sub_nonneg.mpr (le_max_left L 0)) (sq_nonneg ‖z‖)])

theorem actual_borel_ray_remainder_exponential (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (η : ℝ) (hη : 0<η) :
    ∃ L ν : ℝ,0≤L ∧ 0<ν ∧ ∀ p : ℂ,‖p‖=1→η≤|p.im|→∀ t : ℝ, 0<t→
      ‖diskExtendedBorel c C q hc3 hC hq hc ((t:ℂ)*p)-leadWiener‖≤L*t^2*Real.exp (ν*t) := by
  obtain ⟨δ,M,hδ,hM,hseed⟩ := actual_borel_seed_quadratic_remainder c C q hc3 hC hq hc
  obtain ⟨B,ν,hB,hν,hgrowth⟩ := actual_sector_exponential_growth c C q hc3 hC hq hc η hη
  let L := max M ((B+‖leadWiener‖)/δ^2)
  have hL : 0≤L := hM.trans (le_max_left _ _)
  refine ⟨L,ν,hL,hν,?_⟩
  intro p hp hpi t ht
  have htNorm : ‖(t:ℂ)*p‖=t := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,hp,mul_one]
  have he : 1≤Real.exp (ν*t) := by rw [←Real.exp_zero];apply Real.exp_le_exp.mpr;positivity
  by_cases hsmall : t<δ
  · have h := hseed ((t:ℂ)*p) (by rwa [htNorm])
    rw [htNorm] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans (le_mul_of_one_le_right (by positivity) he))
  · have h := norm_sub_le (diskExtendedBorel c C q hc3 hC hq hc ((t:ℂ)*p)) leadWiener
    have h1 := (hgrowth p hp hpi t ht).1
    have h2 := le_mul_of_one_le_right (norm_nonneg leadWiener) he
    have h3 : B+‖leadWiener‖≤L*t^2 := by
      calc
        _ = ((B+‖leadWiener‖)/δ^2)*δ^2 := by field_simp
        _ ≤ L*δ^2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
        _ ≤ L*t^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (le_of_not_gt hsmall) _) hL
    calc
      _ ≤ B*Real.exp (ν*t)+‖leadWiener‖*Real.exp (ν*t) := by linarith
      _ = (B+‖leadWiener‖)*Real.exp (ν*t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)

end KGActual
#print axioms KGActual.actual_borel_seed_quadratic_remainder
#print axioms KGActual.actual_borel_ray_remainder_exponential
