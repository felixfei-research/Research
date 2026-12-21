import CriticalRange.ActualGaussianVectorKernel

/-! Transport from a literal continuous-process finite-law specification
to the actual vectorized anchored event. The independent coordinate
finite law is an explicit defining condition on isotropic fBM, not an
assumption of conditional independence after anchoring. All transports
are pushforwards from the same sample measure. -/

open Set Function MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal ProbabilityTheory

namespace CriticalRange
noncomputable section

variable {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V] [NormedAddCommGroup V]
variable {d : ℕ}

def literalFBMFiniteEval {I : Type} (x : Ω × V → EuclideanSpace ℝ (Fin d))
    (t : I → V) (ω : Ω) (i : Fin d) : I → ℝ :=
  fun j => x (ω,t j) i

def literalFBMScalarFiniteLaw {I : Type} (P : Measure Ω)
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (t : I → V) (i : Fin d) : Measure (I → ℝ) :=
  P.map (fun ω => literalFBMFiniteEval x t ω i)

/-- The usual independent copies description is stated on every actual
finite tuple, including degenerate and repeated tuples. This is a law
specification only, with no occupation or Hausdorff consequence supplied. -/
structure IsLiteralIsotropicFBMFiniteLaw (P : Measure Ω)
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (H : ℝ) : Prop where
  gaussian {I : Type} [Fintype I] (t : I → V) (i : Fin d) :
    IsGaussian (literalFBMScalarFiniteLaw P x t i)
  centered {I : Type} [Fintype I] (t : I → V) (i : Fin d) (j : I) :
    (∫ f : I → ℝ, f j ∂literalFBMScalarFiniteLaw P x t i) = 0
  covariance {I : Type} [Fintype I] (t : I → V) (i : Fin d) (j k : I) :
    cov[(fun f : I → ℝ => f j),(fun f : I → ℝ => f k);literalFBMScalarFiniteLaw P x t i] =
      isotropicFBMCovariance H (t j) (t k)
  coordinateProduct {I : Type} [Fintype I] (t : I → V) :
    P.map (literalFBMFiniteEval x t) = Measure.pi (literalFBMScalarFiniteLaw P x t)

private theorem literal_fbm_finite_eval_measurable {I : Type}
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x) (t : I → V) :
    Measurable (literalFBMFiniteEval x t) := by
  exact measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j =>
    (PiLp.continuous_apply (2:ℝ≥0∞) (fun _ : Fin d => ℝ) i).measurable.comp
      (hx.comp (measurable_id.prodMk measurable_const))))

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def literalFBMAnchoredSplitEval (x : Ω × V → EuclideanSpace ℝ (Fin d))
    (t : I → V) (i₀ : I) (j : Option J → I) (ω : Ω) (i : Fin d) :
    (J → ℝ) × ℝ :=
  anchoredGaussianSplit (gaussianAnchorMap i₀ j (literalFBMFiniteEval x t ω i))

theorem literal_fbm_anchored_split_first (x : Ω × V → EuclideanSpace ℝ (Fin d))
    (t : I → V) (i₀ : I) (j : Option J → I) (ω : Ω) (i : Fin d) (k : J) :
    (literalFBMAnchoredSplitEval x t i₀ j ω i).1 k = x (ω,t (j (some k))) i-x (ω,t i₀) i :=
  rfl

theorem literal_fbm_anchored_split_second (x : Ω × V → EuclideanSpace ℝ (Fin d))
    (t : I → V) (i₀ : I) (j : Option J → I) (ω : Ω) (i : Fin d) :
    (literalFBMAnchoredSplitEval x t i₀ j ω i).2 = x (ω,t (j none)) i-x (ω,t i₀) i :=
  rfl

private theorem literal_fbm_anchored_split_eval_measurable
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (t : I → V) (i₀ : I) (j : Option J → I) :
    Measurable (literalFBMAnchoredSplitEval x t i₀ j) := by
  let L : (I → ℝ) →L[ℝ] ((J → ℝ) × ℝ) :=
    (anchoredGaussianSplit (J:=J)).comp (gaussianAnchorMap i₀ j)
  have hf := literal_fbm_finite_eval_measurable x hx t
  exact measurable_pi_lambda _ (fun i => L.continuous.measurable.comp
    ((measurable_pi_apply i).comp hf))

theorem literal_fbm_anchored_split_product_transport
    (P : Measure Ω) (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (H : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (t : I → V) (i₀ : I) (j : Option J → I) :
    P.map (literalFBMAnchoredSplitEval x t i₀ j) =
      Measure.pi (fun i => actualAnchoredSplitLaw (literalFBMScalarFiniteLaw P x t i) i₀ j) := by
  let L : (I → ℝ) →L[ℝ] ((J → ℝ) × ℝ) :=
    (anchoredGaussianSplit (J:=J)).comp (gaussianAnchorMap i₀ j)
  let ξ := literalFBMScalarFiniteLaw P x t
  haveI (i : Fin d) : IsGaussian (ξ i) := law.gaussian t i
  haveI (i : Fin d) : IsProbabilityMeasure ((ξ i).map L) :=
    Measure.isProbabilityMeasure_map L.continuous.measurable.aemeasurable
  let S : (Fin d → I → ℝ) → (Fin d → (J → ℝ) × ℝ) := fun y i => L (y i)
  have hS : Measurable S := measurable_pi_lambda _ (fun i =>
    L.continuous.measurable.comp (measurable_pi_apply i))
  have hL (i : Fin d) : AEMeasurable (L : (I → ℝ) → (J → ℝ) × ℝ) (ξ i) :=
    L.continuous.measurable.aemeasurable
  have hν (i : Fin d) : (ξ i).map L = actualAnchoredSplitLaw (ξ i) i₀ j := by
    unfold actualAnchoredSplitLaw actualAnchoredSampleLaw
    rw [Measure.map_map (anchoredGaussianSplit (J:=J)).continuous.measurable
      (gaussianAnchorMap i₀ j).continuous.measurable]
    rfl
  change P.map (S ∘ literalFBMFiniteEval x t) = _
  rw [← Measure.map_map hS (literal_fbm_finite_eval_measurable x hx t),law.coordinateProduct t]
  change (Measure.pi ξ).map S = _
  rw [show (Measure.pi ξ).map S = Measure.pi (fun i => (ξ i).map L) from Measure.pi_map_pi hL]
  simp_rw [hν]
  rfl

/-- True event step on the original process space, against an arbitrary
measurable event in the literal predecessor block. The response is the
original Euclidean increment, not a substitute random variable. -/
theorem literal_fbm_anchored_process_ball_step
    (d N : ℕ) (P : Measure Ω)
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (H c ε : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (hH : 0<H) (hc : 0<c) (hε : 0≤ε) (hcrit : H*(d:ℝ)=(N:ℝ))
    (hpitt : PittFiniteScalarSLND V H c)
    (t : I → V) (i₀ : I) (j : Option J → I)
    (hp : Injective (fun k : J => t (j (some k))-t i₀))
    (hp0 : ∀ k : J, t (j (some k))-t i₀ ≠ 0)
    (hδ : 0<literalAnchoredNearestPredecessor (fun i => t (j i)-t i₀))
    (A : Set (Fin d → J → ℝ)) (hA : MeasurableSet A) :
    let F := literalFBMAnchoredSplitEval x t i₀ j
    let δ := literalAnchoredNearestPredecessor (fun i => t (j i)-t i₀)
    P {ω | (fun i => (F ω i).1)∈A ∧ dist (x (ω,t (j none))) (x (ω,t i₀)) ≤ 2*ε} ≤
      P {ω | (fun i => (F ω i).1)∈A} *
        min 1 (ENNReal.ofReal ((4/Real.sqrt (2*Real.pi*c))^d*ε^d/δ^N)) := by
  let ξ := literalFBMScalarFiniteLaw P x t
  letI (i : Fin d) : IsGaussian (ξ i) := law.gaussian t i
  let ν : Fin d → Measure ((J → ℝ) × ℝ) := fun i => actualAnchoredSplitLaw (ξ i) i₀ j
  let F := literalFBMAnchoredSplitEval x t i₀ j
  let pr : ((i : Fin d) → (J → ℝ) × ℝ) → (Fin d → J → ℝ) := fun z i => (z i).1
  let re : ((i : Fin d) → (J → ℝ) × ℝ) → (Fin d → ℝ) := fun z i => (z i).2
  let B := vectorCenteredBall d (2*ε)
  let U := {z | pr z∈A ∧ re z∈B}
  have hF : Measurable F := literal_fbm_anchored_split_eval_measurable x hx t i₀ j
  have hpr : Measurable pr := measurable_pi_lambda _ (fun i => measurable_fst.comp (measurable_pi_apply i))
  have hre : Measurable re := measurable_pi_lambda _ (fun i => measurable_snd.comp (measurable_pi_apply i))
  have hB : MeasurableSet B :=
    measurableSet_le (PiLp.continuous_toLp (2:ℝ≥0∞) (fun _ : Fin d => ℝ)).norm.measurable measurable_const
  have hU : MeasurableSet U := (hpr hA).inter (hre hB)
  have hmap : P.map F = Measure.pi ν := literal_fbm_anchored_split_product_transport P x hx H law t i₀ j
  have hRe (ω : Ω) : (toLp (2:ℝ≥0∞) (re (F ω)) : EuclideanSpace ℝ (Fin d)) =
      x (ω,t (j none)) - x (ω,t i₀) := by
    ext i
    exact literal_fbm_anchored_split_second x t i₀ j ω i
  have hUpre : F ⁻¹' U =
      {ω | (fun i => (F ω i).1)∈A ∧ dist (x (ω,t (j none))) (x (ω,t i₀)) ≤ 2*ε} := by
    ext ω
    change (pr (F ω)∈A ∧ ‖(toLp (2:ℝ≥0∞) (re (F ω)) : EuclideanSpace ℝ (Fin d))‖≤2*ε) ↔ _
    simp only [hRe,mem_setOf_eq,dist_eq_norm,pr]
  letI (i : Fin d) : IsGaussian (ν i) := actualAnchoredSplitLaw_gaussian (ξ i) i₀ j
  letI (i : Fin d) : IsProbabilityMeasure ((ν i).map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have hm (i : Fin d) : AEMeasurable (Prod.fst : (J → ℝ) × ℝ → J → ℝ) (ν i) :=
    measurable_fst.aemeasurable
  have hprMap : (Measure.pi ν).map pr = Measure.pi (fun i => (ν i).map Prod.fst) := Measure.pi_map_pi hm
  have hPpre : (Measure.pi fun i => (ν i).map Prod.fst) A = P {ω | (fun i => (F ω i).1)∈A} := by
    rw [← hprMap,← hmap,Measure.map_map hpr hF,Measure.map_apply (hpr.comp hF) hA]
    rfl
  have hcov (i : Fin d) (a b : I) :
      cov[(fun y : I → ℝ => y a),(fun y : I → ℝ => y b);ξ i] =
        isotropicFBMCovariance H (t a) (t b) := law.covariance t i a b
  have hstep := actual_anchored_vector_critical_ball_step d N ξ H c ε hH hc hε hcrit hpitt t i₀ j
    hcov hp hp0 hδ A hA
  change P {ω | (fun i => (F ω i).1)∈A ∧ dist (x (ω,t (j none))) (x (ω,t i₀)) ≤ 2*ε} ≤ _
  rw [← hUpre,← Measure.map_apply hF hU,hmap]
  have htgt : (Measure.pi ν) U ≤ (Measure.pi fun i => (ν i).map Prod.fst) A *
      min 1 (ENNReal.ofReal ((4/Real.sqrt (2*Real.pi*c))^d*ε^d/
        (literalAnchoredNearestPredecessor (fun i => t (j i)-t i₀))^N)) := hstep
  simpa only [hPpre] using htgt

end
end CriticalRange
