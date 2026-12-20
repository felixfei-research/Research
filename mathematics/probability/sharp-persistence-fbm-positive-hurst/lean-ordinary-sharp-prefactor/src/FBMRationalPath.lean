import FBMOriginalLaw
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
First path-law gate: scalar linear laws determine the joint law on the rational
clock, and a continuous reference ordinary fBM transfers a countably
measurable local uniform-continuity condition to the causal realization.
Continuous extension to every real time is a separate gate.
-/

noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) (ν : Measure Ω') [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Finite-dimensional Cramér–Wold readback for possibly different sample spaces. -/
theorem finite_vector_law_from_linear {J : Type*} [Fintype J]
    (X : J → Ω → ℝ) (Y : J → Ω' → ℝ)
    (hX : ∀ j, Measurable (X j)) (hY : ∀ j, Measurable (Y j))
    (hLinear : ∀ c : J → ℝ,
      μ.map (fun ω ↦ ∑ j : J, c j * X j ω) = ν.map (fun ω ↦ ∑ j : J, c j * Y j ω)) :
    μ.map (fun ω ↦ (X · ω)) = ν.map (fun ω ↦ (Y · ω)) := by
  classical
  let E := EuclideanSpace ℝ J
  let e : E ≃ᵐ (J → ℝ) := EuclideanSpace.measurableEquiv J
  let A : Ω → E := fun ω ↦ e.symm (X · ω)
  let B : Ω' → E := fun ω ↦ e.symm (Y · ω)
  have hA : Measurable A := e.symm.measurable.comp (measurable_pi_iff.mpr hX)
  have hB : Measurable B := e.symm.measurable.comp (measurable_pi_iff.mpr hY)
  have hMap : μ.map A = ν.map B := by
    apply Measure.ext_of_charFun
    funext z
    let dot : E → ℝ := fun x ↦ ⟪x,z⟫_ℝ
    have hdot : Measurable dot :=
      (show Continuous (fun x : E ↦ ⟪x,z⟫_ℝ) from continuous_id.inner continuous_const).measurable
    have hAx : dot ∘ A = (fun ω ↦ ∑ j : J, z j * X j ω) := by
      funext ω
      change ⟪WithLp.toLp 2 (X · ω), z⟫_ℝ = _
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ⟪X j ω, z j⟫_ℝ = _
      simp [mul_comm]
    have hBx : dot ∘ B = (fun ω ↦ ∑ j : J, z j * Y j ω) := by
      funext ω
      change ⟪WithLp.toLp 2 (Y · ω), z⟫_ℝ = _
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ⟪Y j ω, z j⟫_ℝ = _
      simp [mul_comm]
    have hProjection : (μ.map A).map dot = (ν.map B).map dot := by
      rw [Measure.map_map hdot hA, Measure.map_map hdot hB, hAx, hBx]
      exact hLinear (fun j ↦ z j)
    have hChar (M : Measure E) :
        charFun M z = charFun (M.map dot) (1 : ℝ) := by
      rw [charFun_apply, charFun_apply_real]
      let φ : ℝ → ℂ := fun x ↦ Complex.exp (((1 : ℝ) : ℂ)*(x : ℂ)*Complex.I)
      calc
        _ = ∫ x : E, φ (dot x) ∂M := by simp [φ, dot]
        _ = _ := (integral_map (f := φ) hdot.aemeasurable (by
          unfold φ
          fun_prop)).symm
    rw [hChar, hProjection, ← hChar]
  have hup := congrArg (Measure.map e) hMap
  rw [Measure.map_map e.measurable hA, Measure.map_map e.measurable hB] at hup
  simpa [A, B, Function.comp_def] using hup

/-- Finite restrictions determine the countable-clock law across different
sample spaces. No full path-space distribution is assumed. -/
theorem clock_law_from_finite_restrictions {J : Type*} (X : J → Ω → ℝ) (Y : J → Ω' → ℝ)
    (hX : ∀ j, Measurable (X j)) (hY : ∀ j, Measurable (Y j))
    (hFinite : ∀ s : Finset J,
      μ.map (fun ω ↦ s.restrict (X · ω)) = ν.map (fun ω ↦ s.restrict (Y · ω))) :
    μ.map (fun ω ↦ (X · ω)) = ν.map (fun ω ↦ (Y · ω)) := by
  have hμ := isProjectiveLimit_map (P := μ) (X := X) (measurable_pi_iff.mpr hX).aemeasurable
  have hν := isProjectiveLimit_map (P := ν) (X := Y) (measurable_pi_iff.mpr hY).aemeasurable
  simp_rw [hFinite] at hμ
  exact hμ.unique hν

abbrev RationalClock := {q : ℚ // 0 ≤ q}

def rationalTime (q : RationalClock) : ℝ := (q.1 : ℝ)

lemma rationalTime_nonneg (q : RationalClock) : 0 ≤ rationalTime q := by
  unfold rationalTime
  exact_mod_cast q.2

/-- Local uniform continuity on each bounded rational interval is a countable
event. It is strong enough for a unique continuous extension to all t≥0. -/
def RationalPathRegular (f : RationalClock → ℝ) : Prop :=
  ∀ m n : ℕ, ∃ k : ℕ, ∀ a b : RationalClock,
    (rationalTime a ≤ m ∧ rationalTime b ≤ m ∧
      |rationalTime a-rationalTime b| < 1/((k : ℝ)+1)) →
    |f a - f b| ≤ 1/((n : ℝ)+1)

theorem measurableSet_rationalPathRegular :
    MeasurableSet {f : RationalClock → ℝ | RationalPathRegular f} := by
  let E (m n k : ℕ) (a b : RationalClock) : Set (RationalClock → ℝ) :=
    {f | (rationalTime a ≤ m ∧ rationalTime b ≤ m ∧
      |rationalTime a-rationalTime b| < 1/((k : ℝ)+1)) →
      |f a-f b| ≤ 1/((n : ℝ)+1)}
  have heq : {f : RationalClock → ℝ | RationalPathRegular f} =
      ⋂ m : ℕ, ⋂ n : ℕ, ⋃ k : ℕ, ⋂ a : RationalClock, ⋂ b : RationalClock, E m n k a b := by
    ext f
    simp [E, RationalPathRegular]
  rw [heq]
  refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_
  change MeasurableSet {f : RationalClock → ℝ | (rationalTime a ≤ m ∧ rationalTime b ≤ m ∧
      |rationalTime a-rationalTime b| < 1/((k : ℝ)+1)) →
      |f a-f b| ≤ 1/((n : ℝ)+1)}
  by_cases h : rationalTime a ≤ m ∧ rationalTime b ≤ m ∧
    |rationalTime a-rationalTime b| < 1/((k : ℝ)+1)
  · have hm (q : RationalClock) : Measurable (fun f : RationalClock → ℝ ↦ f q) :=
      measurable_pi_apply q
    have hS : {f : RationalClock → ℝ | (rationalTime a ≤ m ∧ rationalTime b ≤ m ∧
          |rationalTime a-rationalTime b| < 1/((k : ℝ)+1)) →
          |f a-f b| ≤ 1/((n : ℝ)+1)} = {f | |f a-f b| ≤ 1/((n : ℝ)+1)} := by
      ext f
      exact ⟨fun hp ↦ hp h, fun hp _ ↦ hp⟩
    rw [hS]
    exact measurableSet_le (((hm a).sub (hm b)).abs) measurable_const
  · have hU : {f : RationalClock → ℝ | (rationalTime a ≤ m ∧ rationalTime b ≤ m ∧
          |rationalTime a-rationalTime b| < 1/((k : ℝ)+1)) →
          |f a-f b| ≤ 1/((n : ℝ)+1)} = univ := by
      ext f
      exact ⟨fun _ ↦ mem_univ _, fun _ hp ↦ False.elim (h hp)⟩
    rw [hU]
    exact MeasurableSet.univ

theorem rational_regular_of_continuous (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) :
    RationalPathRegular (fun q ↦ f (rationalTime q)) := by
  intro m n
  have hε : 0 < (1 : ℝ)/((n : ℝ)+1) := by positivity
  have hc : ContinuousOn f (Icc 0 (m : ℝ)) := hf.mono fun _ hu ↦ hu.1
  obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) _ hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨k, fun a b h ↦ ?_⟩
  have ha : rationalTime a ∈ Icc 0 (m : ℝ) := ⟨rationalTime_nonneg a,h.1⟩
  have hb : rationalTime b ∈ Icc 0 (m : ℝ) := ⟨rationalTime_nonneg b,h.2.1⟩
  have hh : dist (rationalTime a) (rationalTime b) < δ := by
    rw [Real.dist_eq]
    exact h.2.2.trans hk
  have hd := hUC (rationalTime a) ha (rationalTime b) hb hh
  exact (by simpa only [Real.dist_eq] using hd : |f (rationalTime a)-f (rationalTime b)| < _).le

theorem ae_rational_regular_of_reference (X : RationalClock → Ω → ℝ) (B : ℝ → Ω' → ℝ)
    (hX : ∀ q, Measurable (X q)) (hB : ∀ t, Measurable (B t))
    (hLaw : μ.map (fun ω ↦ (X · ω)) = ν.map (fun ω q ↦ B (rationalTime q) ω))
    (hCont : ∀ᵐ ω ∂ν, ContinuousOn (fun t ↦ B t ω) (Ici 0)) :
    ∀ᵐ ω ∂μ, RationalPathRegular (X · ω) := by
  let S : Set (RationalClock → ℝ) := {f | RationalPathRegular f}
  have hS : MeasurableSet Sᶜ := measurableSet_rationalPathRegular.compl
  have hYm : Measurable (fun (ω : Ω') (q : RationalClock) ↦ B (rationalTime q) ω) :=
    measurable_pi_iff.mpr fun q ↦ hB (rationalTime q)
  have hy : (ν.map (fun ω q ↦ B (rationalTime q) ω)) Sᶜ = 0 := by
    rw [Measure.map_apply hYm hS]
    exact ae_iff.mp (hCont.mono fun ω hω ↦ rational_regular_of_continuous _ hω)
  have hx : (μ.map (fun ω ↦ (X · ω))) Sᶜ = 0 := by rwa [hLaw]
  rw [Measure.map_apply (measurable_pi_iff.mpr hX) hS] at hx
  exact ae_iff.mpr hx


/-- An independently given continuous normalized fBM on the reference space.
Only its original rational finite-dimensional laws and ordinary sample
continuity are supplied; no causal path law is a field. -/
structure ContinuousOrdinaryFBM (H : PositiveHurst) (P : Measure Ω') where
  B : ℝ → Ω' → ℝ
  measurable_B : ∀ t, Measurable (B t)
  continuous_nonnegative : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ B t ω) (Ici 0)
  finite_normal_law : ∀ (s : Finset RationalClock) (c : s → ℝ),
    P.map (fun ω ↦ ∑ j : s, c j * B (rationalTime (j : RationalClock)) ω) =
      gaussianReal 0
        ⟨∑ i : s, ∑ j : s, c i*c j *
          originalCovariance H (rationalTime (i : RationalClock)) (rationalTime (j : RationalClock)),
          by
            rw [← originalKernel_sum_cov H (fun j : s ↦ rationalTime (j : RationalClock))
              (fun j ↦ rationalTime_nonneg (j : RationalClock)) c Finset.univ]
            exact sq_nonneg _⟩

section ActualCausalRationals

variable {I : Type*} [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable (H : PositiveHurst)

def originalRationalSample (q : RationalClock) : Ω → ℝ :=
  (Lp.aestronglyMeasurable (originalProcess μ G b H (rationalTime q))).mk
    (originalProcess μ G b H (rationalTime q) : Ω → ℝ)

theorem measurable_originalRationalSample (q : RationalClock) :
    Measurable (originalRationalSample μ G b H q) :=
  (Lp.aestronglyMeasurable (originalProcess μ G b H (rationalTime q))).measurable_mk

theorem ae_originalRationalSample (q : RationalClock) :
    originalRationalSample μ G b H q =ᵐ[μ] originalProcess μ G b H (rationalTime q) :=
  (Lp.aestronglyMeasurable (originalProcess μ G b H (rationalTime q))).ae_eq_mk.symm

theorem originalRationalSample_finite_law [IsCountablyGenerated (atTop : Filter (Finset I))]
    (s : Finset RationalClock) (c : s → ℝ) :
    μ.map (fun ω ↦ ∑ j : s, c j * originalRationalSample μ G b H (j : RationalClock) ω) =
      gaussianReal 0
        ⟨∑ i : s, ∑ j : s, c i*c j *
          originalCovariance H (rationalTime (i : RationalClock)) (rationalTime (j : RationalClock)),
          by
            rw [← originalKernel_sum_cov H (fun j : s ↦ rationalTime (j : RationalClock))
              (fun j ↦ rationalTime_nonneg (j : RationalClock)) c Finset.univ]
            exact sq_nonneg _⟩ := by
  have ha : ∀ᵐ ω ∂μ, ∀ j : s, originalRationalSample μ G b H (j : RationalClock) ω =
      originalProcess μ G b H (rationalTime (j : RationalClock)) ω :=
    ae_all_iff.mpr fun j ↦ ae_originalRationalSample μ G b H (j : RationalClock)
  have he :
    (fun ω ↦ ∑ j : s, c j * originalRationalSample μ G b H (j : RationalClock) ω) =ᵐ[μ]
      fun ω ↦ ∑ j : s, c j * originalProcess μ G b H (rationalTime (j : RationalClock)) ω := by
    filter_upwards [ha] with ω hω
    simp_rw [hω]
  rw [Measure.map_congr he]
  exact originalProcess_finite_law_covariance μ G b H (fun j : s ↦ rationalTime (j : RationalClock))
    (fun j ↦ rationalTime_nonneg (j : RationalClock)) c Finset.univ

theorem originalRationalSample_reference_law [IsCountablyGenerated (atTop : Filter (Finset I))]
    (R : ContinuousOrdinaryFBM H ν) :
    μ.map (fun ω ↦ (originalRationalSample μ G b H · ω)) =
      ν.map (fun ω q ↦ R.B (rationalTime q) ω) := by
  refine clock_law_from_finite_restrictions μ ν (originalRationalSample μ G b H)
    (fun q ↦ R.B (rationalTime q)) (measurable_originalRationalSample μ G b H)
    (fun q ↦ R.measurable_B (rationalTime q)) fun s ↦ ?_
  exact finite_vector_law_from_linear μ ν (fun j : s ↦ originalRationalSample μ G b H (j : RationalClock))
    (fun j : s ↦ R.B (rationalTime (j : RationalClock)))
    (fun j ↦ measurable_originalRationalSample μ G b H (j : RationalClock))
    (fun j ↦ R.measurable_B (rationalTime (j : RationalClock)))
    (fun c ↦ (originalRationalSample_finite_law μ G b H s c).trans (R.finite_normal_law s c).symm)

theorem originalRationalSample_regular [IsCountablyGenerated (atTop : Filter (Finset I))]
    (R : ContinuousOrdinaryFBM H ν) :
    ∀ᵐ ω ∂μ, RationalPathRegular (originalRationalSample μ G b H · ω) :=
  ae_rational_regular_of_reference μ ν (originalRationalSample μ G b H) R.B
    (measurable_originalRationalSample μ G b H) R.measurable_B
    (originalRationalSample_reference_law μ ν G b H R) R.continuous_nonnegative

end ActualCausalRationals

#print axioms finite_vector_law_from_linear
#print axioms originalRationalSample_reference_law
#print axioms originalRationalSample_regular

end PositiveHurstFBM
