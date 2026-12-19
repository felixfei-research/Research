import HardyRadialRate
import Mathlib.Probability.Distributions.Gaussian.Real

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace HardyShortTime

noncomputable def wasserstein2Sq (m n : Measure ℝ) : ℝ≥0∞ :=
  sInf { c | ∃ q : Measure (ℝ × ℝ), q.map Prod.fst = m ∧ q.map Prod.snd = n ∧
    c = ∫⁻ x, ENNReal.ofReal ((x.1-x.2)^2) ∂q }

noncomputable def wasserstein2 (m n : Measure ℝ) : ℝ :=
  Real.sqrt (wasserstein2Sq m n).toReal

theorem actual_Gaussian_coupling {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X G : Ω → ℝ)
    (hX : Measurable X) (hG : Measurable G) {v σ : ℝ≥0} (hv : 0 < v)
    (hgauss : μ.map G = gaussianReal 0 v)
    (hg2 : Integrable (fun ω => (G ω)^2) μ)
    (hmom : (∫ ω, (G ω)^2 ∂μ) = v)
    (hrem : Integrable (fun ω => (X ω-G ω)^2) μ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hV : (∫ ω, (X ω-G ω)^2 ∂μ) ≤ A)
    (hvar : |(v:ℝ)-σ| ≤ B) :
    wasserstein2 (μ.map X) (gaussianReal 0 σ) ≤ Real.sqrt (2*(A+B)) := by
  let c := Real.sqrt (σ:ℝ)/Real.sqrt (v:ℝ)
  let Y := fun ω => c*G ω
  have hy : Measurable Y := measurable_const.mul hG
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have hs : 0 ≤ (σ:ℝ) := σ.2
  have hc : c^2*(v:ℝ) = σ := by
    dsimp [c]
    rw [div_pow, Real.sq_sqrt hs, Real.sq_sqrt hv'.le]
    field_simp
  have hcNN : (Real.toNNReal (c^2)) * v = σ := by
    apply NNReal.eq
    rw [NNReal.coe_mul,Real.coe_toNNReal _ (sq_nonneg _)]
    exact hc
  have hYL : μ.map Y = gaussianReal 0 σ := by
    change Measure.map ((fun x : ℝ => c*x) ∘ G) μ = _
    have hp : Measurable (fun x : ℝ => c*x) := measurable_const.mul measurable_id
    rw [← Measure.map_map hp hG,hgauss]
    have hh := gaussianReal_map_const_mul (μ := (0:ℝ)) (v := v) c
    rw [hh, mul_zero]
    congr 1
    apply NNReal.eq
    simpa only [NNReal.coe_mul] using hc
  let q := μ.map (fun ω => (X ω,Y ω))
  have hxy := hX.prodMk hy
  have qx : q.map Prod.fst = μ.map X := Measure.map_map measurable_fst hxy
  have qy : q.map Prod.snd = gaussianReal 0 σ := by
    rw [show q.map Prod.snd = μ.map Y from Measure.map_map measurable_snd hxy, hYL]
  let J : Ω → ℝ := fun ω => 2*((X ω-G ω)^2+(1-c)^2*(G ω)^2)
  have hJ : Integrable J μ := (hrem.add (hg2.const_mul _)).const_mul _
  have hJ0 : ∀ ω, 0 ≤ J ω := fun _ => by dsimp [J]; positivity
  have hj : ∀ ω, (X ω-Y ω)^2 ≤ J ω := by
    intro ω
    dsimp [Y,J]
    nlinarith [sq_nonneg ((X ω-G ω)-(1-c)*G ω)]
  have he : (1-c)^2*(v:ℝ) = (Real.sqrt (v:ℝ)-Real.sqrt (σ:ℝ))^2 := by
    dsimp [c]
    have hv0 := (Real.sqrt_pos.2 hv').ne'
    field_simp
    nlinarith [Real.sq_sqrt hv'.le]
  have hsq : (Real.sqrt (v:ℝ)-Real.sqrt (σ:ℝ))^2 ≤ |(v:ℝ)-σ| := by
    rcases le_total (v:ℝ) (σ:ℝ) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      have hh := Real.sqrt_le_sqrt h
      nlinarith [Real.sq_sqrt hv'.le,Real.sq_sqrt hs,
        mul_nonneg (Real.sqrt_nonneg (v:ℝ)) (sub_nonneg.mpr hh)]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have hh := Real.sqrt_le_sqrt h
      nlinarith [Real.sq_sqrt hv'.le,Real.sq_sqrt hs,
        mul_nonneg (Real.sqrt_nonneg (σ:ℝ)) (sub_nonneg.mpr hh)]
  have hJb : (∫ ω,J ω ∂μ) ≤ 2*(A+B) := by
    dsimp [J]; rw [integral_const_mul, integral_add hrem (hg2.const_mul _),
      integral_const_mul, hmom, he]
    linarith [hsq.trans hvar]
  have hm : Measurable (fun x : ℝ×ℝ => ENNReal.ofReal ((x.1-x.2)^2)) :=
    (measurable_fst.sub measurable_snd).pow_const 2 |>.ennreal_ofReal
  have hW : wasserstein2Sq (μ.map X) (gaussianReal 0 σ) ≤ ENNReal.ofReal (2*(A+B)) := by
    have hb : wasserstein2Sq (μ.map X) (gaussianReal 0 σ) ≤
        ∫⁻ x, ENNReal.ofReal ((x.1-x.2)^2) ∂q :=
      sInf_le (show ∃ a : Measure (ℝ × ℝ), a.map Prod.fst = μ.map X ∧
        a.map Prod.snd = gaussianReal 0 σ ∧
        (∫⁻ x, ENNReal.ofReal ((x.1-x.2)^2) ∂q) =
        ∫⁻ x, ENNReal.ofReal ((x.1-x.2)^2) ∂a from ⟨q,qx,qy,rfl⟩)
    refine hb.trans ?_
    rw [show q = μ.map (fun ω => (X ω,Y ω)) from rfl,lintegral_map hm hxy]
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (J ω) ∂μ := lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal (hj ω))
      _ = ENNReal.ofReal (∫ ω,J ω ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hJ (ae_of_all _ hJ0)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hJb
  unfold wasserstein2
  apply Real.sqrt_le_sqrt
  have hb0 : 0 ≤ 2*(A+B) := by positivity
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hW
  rwa [ENNReal.toReal_ofReal hb0] at hh
end HardyShortTime
