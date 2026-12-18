import GWStepMoments

open scoped BigOperators ENNReal NNReal
open Finset SimpleGraph GWFringe MeasureTheory Set
noncomputable section
namespace GWCover
attribute [local instance] Classical.propDecidable

def normalizedDiameter {n : ℕ} (x : Word n) : ℝ :=
  max 1 (((Finset.univ : Finset (Fin (n+1) × Fin (n+1))).sup
    fun z=>(wordGraph x).dist z.1 z.2 : ℕ)/Real.sqrt (n+1:ℕ))

def annealedStepLaw {n : ℕ} (p : ℕ→ℝ≥0∞) (ret : Bool) : Measure ℝ≥0 :=
  Measure.sum fun x : Word n=>treeSampleWeight p x • Measure.sum fun t : ℕ=>
    wordCompleteMass x ret t • Measure.dirac (Real.toNNReal ((t:ℝ)/normalizedStepScale n))

theorem annealedStepLaw_evaluate {n : ℕ} (p : ℕ→ℝ≥0∞) (ret : Bool) (F : ℝ≥0→ℝ≥0∞) :
    (∫⁻ x,F x ∂annealedStepLaw (n:=n) p ret) =
      ∫⁻ x : Word n,∑' t : ℕ,wordCompleteMass x ret t *
        F (Real.toNNReal ((t:ℝ)/normalizedStepScale n)) ∂treeLaw p := by
  unfold annealedStepLaw
  rw [treeLaw_lintegral,lintegral_sum_measure]
  apply tsum_congr
  intro x
  rw [lintegral_smul_measure,lintegral_sum_measure]
  change treeSampleWeight p x * _ = treeSampleWeight p x * _
  congr 1
  apply tsum_congr
  intro t
  rw [lintegral_smul_measure,lintegral_dirac]
  rfl

theorem annealedStepLaw_isProbability {n : ℕ} (p : ℕ→ℝ≥0∞) (ret : Bool)
    (hp : ∑' j,p j=1) (hn : totalMass (n:=n) p≠0)
    (hF : ∀ x : Word n,worstCoverMean x<⊤) :
    IsProbabilityMeasure (annealedStepLaw (n:=n) p ret) := by
  letI := treeLaw_isProbability p hp hn
  constructor
  rw [←lintegral_one,annealedStepLaw_evaluate]
  simp only [mul_one,wordCompleteMass_sum _ _ (hF _),lintegral_one,measure_univ]

theorem annealed_step_moment_uniform {n : ℕ} (p : ℕ→ℝ≥0∞)
    (hp : ∑' j,p j=1) (hn : totalMass (n:=n) p≠0)
    (ret : Bool) (K b d : ℝ) (hK : 0≤K) (hb : 0≤b) (hd : 0≤d)
    (A : Word n→ℝ) (hA : ∀ x,0≤A x)
    (hDudley : ∀ x, A x ≤ b*(∫ u in (0:ℝ)..Real.sqrt (normalizedDiameter x),
      entropyIntegrand (continuousCover x) u))
    (hDLP : ∀ x, worstCoverMean x ≤ ENNReal.ofReal (normalizedStepScale n*(d*A x^2)))
    (hTall : ∀ r : ℕ, 1≤r → r*r≤n+1 →
      (∫⁻ x, ((wordTall x r).card:ℝ≥0∞) ∂treeLaw (n:=n) p) ≤ ENNReal.ofReal (K*(n+1:ℕ)/r))
    (q : ℕ) (hq : 0<q) (H : ℝ≥0∞)
    (hH : (∫⁻ x : Word n,ENNReal.ofReal ((normalizedDiameter x)^(2*q)) ∂treeLaw p)≤H) :
    (∫⁻ x, (↑x:ℝ≥0∞)^q ∂annealedStepLaw (n:=n) p ret) ≤
      ENNReal.ofReal (momentConstant q * 16^q) *
        (annealedConstant b d q * (H+1+ENNReal.ofReal (17+32*K)*2)+1) := by
  letI := treeLaw_isProbability p hp hn
  let T := normalizedWorstMean (n:=n)
  have hT0 (x) : 0≤T x := div_nonneg ENNReal.toReal_nonneg (zero_le_one.trans (normalizedStepScale_one_le n))
  have hF (x) : worstCoverMean x<⊤ := (hDLP x).trans_lt ENNReal.ofReal_lt_top
  have hDLP' (x) : T x ≤ d*(A x)^2 := by
    have hS : 0<normalizedStepScale n := zero_lt_one.trans_le (normalizedStepScale_one_le n)
    have hh := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (hDLP x)
    rw [ENNReal.toReal_ofReal (by positivity : 0≤normalizedStepScale n*(d*A x^2))] at hh
    change (worstCoverMean x).toReal / normalizedStepScale n ≤ _
    exact (div_le_iff₀ hS).mpr (by nlinarith)
  let μ := treeLaw (n:=n) p
  let C := ENNReal.ofReal (17+32*K)*2
  have hbT :
      (∫⁻ x, ENNReal.ofReal (T x^q) ∂μ)≤annealedConstant b d q*(H+1+C) :=
    annealed_quenched_mean_bound μ continuousCover normalizedDiameter coverBudget A T
      continuousCover_nonneg continuousCover_antitone (fun _=>le_max_left _ _)
      (fun _=>ENNReal.toReal_nonneg) (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable hA hT0 actual_cover_budget_dominates
      (fun x=>entropyIntegrand_integrable x _ _) (fun x=>entropyIntegrand_integrable x _ _)
      b d hb hd hDudley hDLP' q C H (actual_cover_budget_mean p hp hn K hK hTall) hH
  have hMC : 0≤momentConstant q := tsum_nonneg fun _=>by positivity
  let J := ENNReal.ofReal (momentConstant q * 16^q)
  have hBound (x : Word n) : wordStepMoment x ret q ≤ J*(ENNReal.ofReal (T x^q)+1) := by
    have he := word_step_moment_le x ret q hq (hF x)
    refine he.trans ?_
    have hh := add_pow_bound (mul_nonneg (by norm_num : 0≤(8:ℝ)) (hT0 x)) (show 0≤(4:ℝ) by norm_num) q
    rw [mul_pow] at hh
    have h44 : (4:ℝ)^q≤8^q := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : (8*T x+4)^q≤(16:ℝ)^q*(T x^q+1) := calc
      _ ≤ 2^q*(8^q*T x^q+8^q) := hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left h44 _) (by positivity))
      _ = _ := by rw [show (16:ℝ)=2*8 by norm_num,mul_pow]; ring
    unfold J
    rw [←ENNReal.ofReal_one,←ENNReal.ofReal_add (pow_nonneg (hT0 x) q) (show 0≤(1:ℝ) by norm_num),
      ←ENNReal.ofReal_mul (mul_nonneg hMC (by positivity))]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hp hMC])
  rw [annealedStepLaw_evaluate]
  have hEq (t : ℕ) : ((Real.toNNReal ((t:ℝ)/normalizedStepScale n):ℝ≥0∞)^q) =
      ENNReal.ofReal (((t:ℝ)/normalizedStepScale n)^q) := by
    rw [ENNReal.ofReal_pow (div_nonneg (by positivity) (zero_le_one.trans (normalizedStepScale_one_le n)))]
    rfl
  simp_rw [hEq]
  change (∫⁻ x : Word n,wordStepMoment x ret q ∂μ)≤_
  calc
    _ ≤ ∫⁻ x : Word n,J*(ENNReal.ofReal (T x^q)+1) ∂μ := lintegral_mono hBound
    _ = J*((∫⁻ x : Word n,ENNReal.ofReal (T x^q) ∂μ)+1) := by
      rw [lintegral_const_mul'' _ (measurable_of_countable _).aemeasurable,lintegral_add_right _ measurable_const,
        lintegral_one,measure_univ]
    _ ≤ _ := mul_le_mul_left' (add_le_add_right hbT 1) _

#print axioms annealed_step_moment_uniform
end GWCover
