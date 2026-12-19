import BCCWave
import Mathlib.Probability.Distributions.Gaussian.Real
open BCCCloud MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace CriticalWave

noncomputable def tilt {Ω : Type*} (X : Ω→ℝ) (v : ℝ) (ω : Ω) :=
  Real.exp (X ω - v/2)

noncomputable def normP {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Ω→ℝ) (p : ℝ) := (∫ ω,|u ω|^p ∂μ)^(1/p)

theorem actual_gaussian_tilt_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω→ℝ} (hX : Measurable X) {v : ℝ≥0}
    (hLaw : μ.map X=gaussianReal 0 v) {q : ℝ} (hq : 0<q) :
    MemLp (tilt X v) (ENNReal.ofReal q) μ ∧
      normP μ (tilt X v) q=Real.exp ((v:ℝ)*(q-1)/2) := by
  have hE : Integrable (fun ω => Real.exp (q*X ω)) μ :=
    mgf_pos_iff.1 (by rw [mgf_gaussianReal hLaw]; positivity)
  have hR (ω : Ω) : |tilt X v ω|^q=Real.exp (-q*(v:ℝ)/2)*Real.exp (q*X ω) := by
    unfold tilt
    rw [abs_of_pos (Real.exp_pos _),← Real.exp_mul,← Real.exp_add]
    congr 1
    ring
  have hR' (ω : Ω) : ‖tilt X v ω‖^q=Real.exp (-q*(v:ℝ)/2)*Real.exp (q*X ω) := by
    simpa only [Real.norm_eq_abs] using hR ω
  have hI : Integrable (fun ω=>‖tilt X v ω‖^q) μ := by simp_rw [hR']; exact hE.const_mul _
  have hM : Measurable (tilt X v) := by unfold tilt; fun_prop
  have hq' : ENNReal.ofReal q≠0 := (ENNReal.ofReal_pos.2 hq).ne'
  constructor
  · refine (memLp_norm_rpow_iff (p:=ENNReal.ofReal q) hM.aestronglyMeasurable hq' ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.div_self hq' ENNReal.ofReal_ne_top, memLp_one_iff_integrable,ENNReal.toReal_ofReal hq.le]
    exact hI
  · unfold normP
    simp_rw [hR]
    rw [integral_const_mul,← mgf,mgf_gaussianReal hLaw,← Real.exp_add,← Real.exp_mul]
    congr 1
    field_simp [hq.ne']
    ring

theorem physical_holder_tilt_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X u : Ω→ℝ} (hX : Measurable X) {v : ℝ≥0}
    (hLaw : μ.map X=gaussianReal 0 v) {p : ℝ} (hp : 1<p)
    (hU : MemLp u (ENNReal.ofReal p) μ)
    (hPair : Integrable (fun ω=>u ω*tilt X v ω) μ)
    (hPairAbs : Integrable (fun ω=>|u ω| * tilt X v ω) μ) :
    Real.exp (-((v:ℝ)/(2*(p-1))))*(∫ ω,u ω*tilt X v ω ∂μ) ≤ normP μ u p := by
  let q := p/(p-1)
  have hq : 0<q := div_pos (zero_lt_one.trans hp) (by linarith)
  have hc : p.HolderConjugate q := Real.holderConjugate_iff.2 ⟨hp,by
    dsimp [q]; field_simp [show p≠0 by linarith,show p-1≠0 by linarith]; ring⟩
  have hG := actual_gaussian_tilt_norm hX hLaw hq
  have h := integral_mul_norm_le_Lp_mul_Lq hc hU hG.1
  simp only [Real.norm_eq_abs] at h
  have he (ω : Ω) : |tilt X v ω|=tilt X v ω := abs_of_pos (Real.exp_pos _)
  simp only [he] at h
  have he' : normP μ u p * normP μ (tilt X v) q=normP μ u p*Real.exp ((v:ℝ)/(2*(p-1))) := by
    rw [hG.2]
    congr 2
    dsimp [q]
    field_simp [show p-1≠0 by linarith]
    ring
  have hpw : (∫ ω,u ω*tilt X v ω ∂μ) ≤ normP μ u p*Real.exp ((v:ℝ)/(2*(p-1))) := by
    refine (integral_mono hPair hPairAbs (fun ω=>mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)).trans ?_
    rw [← he']
    simpa only [normP,he] using h
  calc
    _ ≤ Real.exp (-((v:ℝ)/(2*(p-1))))*(normP μ u p*Real.exp ((v:ℝ)/(2*(p-1)))) :=
      mul_le_mul_of_nonneg_left hpw (Real.exp_pos _).le
    _ = _ := by rw [mul_left_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

end CriticalWave
