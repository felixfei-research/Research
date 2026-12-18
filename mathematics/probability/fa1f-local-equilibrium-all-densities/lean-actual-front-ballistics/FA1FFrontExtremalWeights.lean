import FA1FHealthyCesaroResidual
import GibbsGenericCompact
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace FA1FFront

def centeredWeight (ρ : Measure State) (c : ℝ) (F : FrontContinuumObs) : State → ℝ :=
  fun x => 1+c*(F x-∫ y,F y ∂ρ)

lemma centeredWeight_integrable (ρ : Measure State) [IsFiniteMeasure ρ] (c : ℝ)
    (F : FrontContinuumObs) : Integrable (centeredWeight ρ c F) ρ :=
  (integrable_const 1).add (((F.integrable ρ).sub (integrable_const _)).const_mul c)

lemma centeredWeight_mean (ρ : Measure State) [IsProbabilityMeasure ρ] (c : ℝ)
    (F : FrontContinuumObs) : (∫ x,centeredWeight ρ c F x ∂ρ)=1 := by
  unfold centeredWeight
  let E := ∫ x,F x ∂ρ
  have H : Integrable (fun x=>F x-E) ρ := (F.integrable ρ).sub (integrable_const E)
  have Hc : Integrable (fun x=>c*(F x-E)) ρ := H.const_mul c
  change (∫ x, (1:ℝ)+c*(F x-E) ∂ρ)=1
  rw [integral_add (integrable_const (1:ℝ)) Hc,integral_const_mul,
    integral_sub (F.integrable ρ) (integrable_const E)]
  simp [E]

lemma centeredWeight_nonneg (ρ : Measure State) [IsProbabilityMeasure ρ] {c : ℝ}
    (hc : |c|≤1/4) (F : FrontContinuumObs) (hF : ∀ x,|F x|≤1) (x : State) :
    0≤centeredWeight ρ c F x := by
  have hI := norm_integral_le_of_norm_le_const (μ:=ρ) (f:=⇑F) (C:=1)
    (Eventually.of_forall (fun y=>by simpa only [Real.norm_eq_abs] using hF y))
  simp only [Real.norm_eq_abs,abs_le,measureReal_univ_eq_one,mul_one] at hI
  have H : |F x-∫ y,F y ∂ρ|≤2 := by
    rw [abs_le]
    have H := abs_le.mp (hF x)
    constructor <;> linarith only [hI.1,hI.2,H.1,H.2]
  have HC : |c*(F x-∫ y,F y ∂ρ)| ≤ (1/4)*2 := by
    rw [abs_mul]
    exact mul_le_mul hc H (abs_nonneg _) (by norm_num)
  have HC' := (abs_le.mp HC).1
  unfold centeredWeight
  linarith only [HC']

def centeredTilt (ρ : Measure State) (c : ℝ) (F : FrontContinuumObs) : Measure State :=
  ρ.withDensity (fun x=>ENNReal.ofReal (centeredWeight ρ c F x))

lemma centeredTilt_probability (ρ : Measure State) [IsProbabilityMeasure ρ] {c : ℝ}
    (hc : |c|≤1/4) (F : FrontContinuumObs) (hF : ∀ x,|F x|≤1) :
    IsProbabilityMeasure (centeredTilt ρ c F) := by
  constructor
  unfold centeredTilt
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (centeredWeight_integrable ρ c F)
      (Eventually.of_forall (centeredWeight_nonneg ρ hc F hF)),centeredWeight_mean,ENNReal.ofReal_one]

lemma centeredTilt_integral_exact (ρ : Measure State) [IsProbabilityMeasure ρ] {c : ℝ}
    (hc : |c|≤1/4) (F g : FrontContinuumObs) (hF : ∀ x,|F x|≤1) :
    (∫ x,g x ∂centeredTilt ρ c F) = (∫ x,g x ∂ρ)+c*((∫ x,F x*g x ∂ρ)-
      (∫ x,F x ∂ρ)*(∫ x,g x ∂ρ)) := by
  have Hcont : Continuous (centeredWeight ρ c F) :=
    continuous_const.add (continuous_const.mul (F.continuous.sub continuous_const))
  have Hden : (fun x=>ENNReal.ofReal (centeredWeight ρ c F x)) =
      (fun x=>((Real.toNNReal (centeredWeight ρ c F x) : ℝ≥0) : ℝ≥0∞)) := rfl
  unfold centeredTilt
  rw [Hden,integral_withDensity_eq_integral_smul Hcont.measurable.real_toNNReal]
  simp only [NNReal.smul_def,Real.coe_toNNReal _ (centeredWeight_nonneg ρ hc F hF _),smul_eq_mul]
  let E := ∫ x,F x ∂ρ
  have H (x : State) : centeredWeight ρ c F x*g x =
      g x+c*(F x*g x-E*g x) := by unfold centeredWeight E; ring
  simp_rw [H]
  have HP : Integrable (fun x=>F x*g x) ρ := (F*g).integrable ρ
  have HQ : Integrable (fun x=>E*g x) ρ := (g.integrable ρ).const_mul E
  have HR : Integrable (fun x=>c*(F x*g x-E*g x)) ρ := (HP.sub HQ).const_mul c
  rw [integral_add (g.integrable ρ) HR,integral_const_mul,
    integral_sub HP HQ,integral_const_mul]

def ExtremalStationaryFront (q : ℝ) (ρ : Measure State) : Prop :=
  StationaryFront q ρ ∧
    ∀ μ ν : Measure State, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      StationaryFront q μ → StationaryFront q ν →
      (1/2:ℝ≥0∞) • μ+(1/2:ℝ≥0∞) • ν=ρ → μ=ρ

def front_Cc (g : FrontContinuumObs) : CompactlySupportedContinuousMap State ℝ :=
  ⟨⟨g,g.continuous⟩,HasCompactSupport.of_compactSpace _⟩

lemma front_weak_cylinder_test (U : Ultrafilter ℕ) (μ : ℕ → Measure State)
    (ν : Measure State)
    (h : ∀ f : CompactlySupportedContinuousMap State ℝ,
      Tendsto (fun n=>∫ x,f x ∂μ n) (U:Filter ℕ) (𝓝 (∫ x,f x ∂ν))) (g : FrontContinuumObs) :
    Tendsto (fun n=>∫ x,g x ∂μ n) (U:Filter ℕ) (𝓝 (∫ x,g x ∂ν)) := h (front_Cc g)

#print axioms centeredTilt_integral_exact

/-- Extreme invariant probabilities make every bounded, asymptotically
stationary cylinder weight asymptotically uncorrelated with any fixed test.
Both normalized weights are honest positive perturbations of the given law. -/
theorem actual_extremal_weight_decorrelation {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (he : ExtremalStationaryFront q ρ)
    (F : ℕ → FrontContinuumObs) (m : ℕ → ℕ) (hF : ∀ n x, |F n x|≤1)
    (hC : ∀ n, prefixObservable (m n) (F n))
    (hG : Tendsto (fun n=>∫ x,|frontGenerator (m n) q (F n) x| ∂ρ) atTop (𝓝 0))
    (g : FrontContinuumObs) :
    Tendsto (fun n=>(∫ x,F n x*g x ∂ρ)-(∫ x,F n x ∂ρ)*(∫ x,g x ∂ρ)) atTop (𝓝 0) := by
  classical
  let μp := fun n=>centeredTilt ρ (1/4) (F n)
  let μm := fun n=>centeredTilt ρ (-1/4) (F n)
  have hCpos : |(1/4:ℝ)|≤1/4 := by norm_num
  have hCneg : |(-1/4:ℝ)|≤1/4 := by norm_num
  let e (f : FrontContinuumObs) (n : ℕ) := (∫ x,F n x*f x ∂ρ)-
    (∫ x,F n x ∂ρ)*(∫ x,f x ∂ρ)
  have Hp (f : FrontContinuumObs) (n : ℕ) :
      (∫ x,f x ∂μp n)=(∫ x,f x ∂ρ)+(1/4)*e f n :=
    centeredTilt_integral_exact ρ hCpos (F n) f (hF n)
  have Hm (f : FrontContinuumObs) (n : ℕ) :
      (∫ x,f x ∂μm n)=(∫ x,f x ∂ρ)+(-1/4)*e f n :=
    centeredTilt_integral_exact ρ hCneg (F n) f (hF n)
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U hU
  obtain ⟨νp,hνp,Tp⟩ := GibbsFit.Binary.general_exists_actual_weak_ultralimit U μp
    (fun n=>centeredTilt_probability ρ hCpos (F n) (hF n))
  obtain ⟨νm,hνm,Tm⟩ := GibbsFit.Binary.general_exists_actual_weak_ultralimit U μm
    (fun n=>centeredTilt_probability ρ hCneg (F n) (hF n))
  letI := hνp
  letI := hνm
  have Tp' := front_weak_cylinder_test U μp νp Tp
  have Tm' := front_weak_cylinder_test U μm νm Tm
  have HS (c : ℝ) (μ : ℕ→Measure State) (ν : Measure State)
      (TI : ∀ f : FrontContinuumObs,
        Tendsto (fun n=>∫ x,f x ∂μ n) (U:Filter ℕ) (𝓝 (∫ x,f x ∂ν)))
      (HI : ∀ f : FrontContinuumObs, ∀ n,
        (∫ x,f x ∂μ n)=(∫ x,f x ∂ρ)+c*e f n) :
      StationaryFront q ν := by
    intro a b t ht f
    let P := actualFrontOperator a b ht f
    have S : (∫ x,P x ∂ρ)=(∫ x,f x ∂ρ) := he.1 a b t ht f
    have HT := actual_stationary_weighted_transfer a b ht ρ he.1 F m hF hC hG f
    have HT' : Tendsto (fun n=>(∫ x,F n x*P x ∂ρ)-(∫ x,F n x*f x ∂ρ)) atTop (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simpa only [sub_zero,Real.norm_eq_abs] using HT
    have Hdiff : Tendsto (fun n=>(∫ x,P x ∂μ n)-(∫ x,f x ∂μ n)) (U:Filter ℕ) (𝓝 0) := by
      have HT0 := (HT'.mono_left hU).const_mul c
      simp only [mul_zero] at HT0
      apply HT0.congr
      intro n
      rw [HI P n,HI f n]
      unfold e
      rw [S]
      ring
    exact sub_eq_zero.mp (tendsto_nhds_unique ((TI P).sub (TI f)) Hdiff)
  have Eavg : (1/2:ℝ≥0∞) • νp + (1/2:ℝ≥0∞) • νm = ρ := by
    letI : IsFiniteMeasure ((1/2:ℝ≥0∞) • νp) := Measure.smul_finite νp (by norm_num)
    letI : IsFiniteMeasure ((1/2:ℝ≥0∞) • νm) := Measure.smul_finite νm (by norm_num)
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_add_measure (f.integrable _) (f.integrable _),integral_smul_measure,integral_smul_measure]
    norm_num [ENNReal.toReal_div,smul_eq_mul]
    have T := ((Tp' f).const_mul (1/2:ℝ)).add ((Tm' f).const_mul (1/2:ℝ))
    have H (n : ℕ) : (1/2:ℝ)*(∫ x,f x ∂μp n)+(1/2:ℝ)*(∫ x,f x ∂μm n) = ∫ x,f x ∂ρ := by
      rw [Hp,Hm]
      ring
    exact tendsto_nhds_unique (T.congr H) tendsto_const_nhds
  have EF : νp=ρ := he.2 νp νm hνp hνm (HS _ _ _ Tp' Hp) (HS _ _ _ Tm' Hm) Eavg
  have HT := Tp' g
  rw [EF] at HT
  have Hconst : Tendsto (fun _ : ℕ => (∫ x,g x ∂ρ)) (U:Filter ℕ) (𝓝 (∫ x,g x ∂ρ)) := tendsto_const_nhds
  have T := (HT.sub Hconst).const_mul (4:ℝ)
  have Earg (n : ℕ) : (4:ℝ)*((∫ x,g x ∂μp n)-(∫ x,g x ∂ρ))=e g n := by
    rw [Hp]
    ring
  simpa only [sub_self,mul_zero] using T.congr Earg

theorem actual_extremal_healthy_marker_decorrelation (l : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (he : ExtremalStationaryFront q ρ)
    (g : FrontContinuumObs) :
    Tendsto (fun M=>(∫ x,healthyMarkerObs M l x*g x ∂ρ)-
      (∫ x,healthyMarkerObs M l x ∂ρ)*(∫ x,g x ∂ρ)) atTop (𝓝 0) := by
  exact actual_extremal_weight_decorrelation hq.le hQ.le ρ he (fun M=>healthyMarkerObs M l)
    (fun M=>M+l) (fun M=>healthyMarkerObs_bounded M l)
    (fun M=>healthyMarkerCesaro_prefix M l)
    (actual_healthy_marker_generator_residual l hq hQ ρ he.1) g

#print axioms actual_extremal_healthy_marker_decorrelation
end FA1FFront
