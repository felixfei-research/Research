import CriticalRange.ActualAnchoredSLNDInnovation
import CriticalRange.ActualGaussianSmallBall
import Mathlib.MeasureTheory.Constructions.Pi

/-! Integrate the true solved innovation law of every scalar coordinate.
The grouping of scalar products into a joint predecessor vector and a
joint innovation vector uses the pinned measure-preserving finite product law.
The shift can depend on the entire predecessor configuration and the
result is an estimate for the actual jointly measured event. -/

open Set Function MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal BigOperators ProbabilityTheory
namespace CriticalRange
noncomputable section

def splitCoordinatePairs {K P R : Type*} (x : K → P × R) :
    (K → P) × (K → R) :=
  (fun k => (x k).1, fun k => (x k).2)

private theorem splitCoordinatePairs_measurable {K P R : Type*}
    [MeasurableSpace P] [MeasurableSpace R] :
    Measurable (splitCoordinatePairs (K:=K) (P:=P) (R:=R)) :=
  (measurable_pi_lambda _ (fun k => measurable_fst.comp (measurable_pi_apply k))).prodMk
    (measurable_pi_lambda _ (fun k => measurable_snd.comp (measurable_pi_apply k)))

/-- Group independent scalar pair products into the two actual vector blocks. -/
theorem finite_pi_prod_split {K P R : Type*} [Fintype K]
    [MeasurableSpace P] [MeasurableSpace R]
    (μ : K → Measure P) (ν : K → Measure R)
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)] :
    (Measure.pi (fun k => (μ k).prod (ν k))).map splitCoordinatePairs =
      (Measure.pi μ).prod (Measure.pi ν) :=
  (measurePreserving_arrowProdEquivProdArrow P R K μ ν).map_eq

variable {J : Type} [Fintype J] [DecidableEq J]

def vectorInnovationShear (d : ℕ) (a : Fin d → (J → ℝ) →L[ℝ] ℝ)
    (z : Fin d → (J → ℝ) × ℝ) : (Fin d → J → ℝ) × (Fin d → ℝ) :=
  splitCoordinatePairs (fun i => gaussianInnovationShear (a i) (z i))

/-- No vector independence hypothesis: each factor is the actual solved
scalar innovation law, and the vector factorization follows by measurable
pushforward and product grouping. -/
theorem actual_vector_innovation_product (d : ℕ)
    (ξ : Fin d → Measure ((J → ℝ) × ℝ)) [∀ i, IsProbabilityMeasure (ξ i)]
    (a : Fin d → (J → ℝ) →L[ℝ] ℝ) (m : Fin d → ℝ) (v : Fin d → ℝ≥0)
    (hs : ∀ i, (ξ i).map (gaussianInnovationShear (a i)) =
      ((ξ i).map Prod.fst).prod (gaussianReal (m i) (v i))) :
    (Measure.pi ξ).map (vectorInnovationShear d a) =
      (Measure.pi fun i => (ξ i).map Prod.fst).prod (gaussianCoordinateProduct d m v) := by
  let C (i : Fin d) := gaussianInnovationShear (a i)
  have hC (i : Fin d) : Measurable (C i) := (C i).continuous.measurable
  haveI (i : Fin d) : IsProbabilityMeasure ((ξ i).map (C i)) :=
    Measure.isProbabilityMeasure_map (hC i).aemeasurable
  haveI (i : Fin d) : IsProbabilityMeasure ((ξ i).map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have hW : Measurable (fun z : Fin d → (J → ℝ) × ℝ => fun i => C i (z i)) :=
    measurable_pi_lambda _ (fun i => (hC i).comp (measurable_pi_apply i))
  change (Measure.pi ξ).map (splitCoordinatePairs ∘ (fun z i => C i (z i))) = _
  rw [← Measure.map_map splitCoordinatePairs_measurable hW,
    Measure.pi_map_pi (fun i => (hC i).aemeasurable)]
  have hgroup (i : Fin d) : (ξ i).map (C i) =
      ((ξ i).map Prod.fst).prod (gaussianReal (m i) (v i)) := hs i
  simp_rw [hgroup]
  exact finite_pi_prod_split _ _

def vectorCenteredBall (d : ℕ) (r : ℝ) : Set (Fin d → ℝ) :=
  {y | ‖(toLp (2:ℝ≥0∞) y : EuclideanSpace ℝ (Fin d))‖ ≤ r}

private theorem vectorCenteredBall_measurable (d : ℕ) (r : ℝ) :
    MeasurableSet (vectorCenteredBall d r) :=
  measurableSet_le (PiLp.continuous_toLp (2:ℝ≥0∞) (fun _ : Fin d => ℝ)).norm.measurable measurable_const

private theorem gaussian_vector_shift (d : ℕ) (m h : Fin d → ℝ) (v : Fin d → ℝ≥0) :
    (gaussianCoordinateProduct d m v).map (fun y i => y i + h i) =
      gaussianCoordinateProduct d (fun i => m i + h i) v := by
  unfold gaussianCoordinateProduct
  haveI (i : Fin d) :
      IsProbabilityMeasure ((gaussianReal (m i) (v i)).map (fun y => y+h i)) :=
    Measure.isProbabilityMeasure_map ((measurable_id.add_const (h i)).aemeasurable)
  have hh (i : Fin d) : AEMeasurable (fun y : ℝ => y+h i) (gaussianReal (m i) (v i)) :=
    (measurable_id.add_const (h i)).aemeasurable
  rw [Measure.pi_map_pi hh]
  simp_rw [gaussianReal_map_add_const]

/-- Integrate a uniform shifted Gaussian density bound on the actual
joint law. Its predecessor event is an arbitrary Borel condition, not
an independent list of scalar events. -/
theorem actual_vector_gaussian_integrated_ball (d : ℕ)
    (ξ : Fin d → Measure ((J → ℝ) × ℝ)) [∀ i, IsProbabilityMeasure (ξ i)]
    (a : Fin d → (J → ℝ) →L[ℝ] ℝ) (m : Fin d → ℝ) (v : Fin d → ℝ≥0)
    (hs : ∀ i, (ξ i).map (gaussianInnovationShear (a i)) =
      ((ξ i).map Prod.fst).prod (gaussianReal (m i) (v i)))
    (A : Set (Fin d → J → ℝ)) (hA : MeasurableSet A) (r Avar : ℝ)
    (hr : 0 ≤ r) (ha : 0 < Avar) (hv : ∀ i, Avar ≤ (v i:ℝ)) :
    Measure.pi ξ
      {z | (fun i => (z i).1) ∈ A ∧ (fun i => (z i).2) ∈ vectorCenteredBall d r}
      ≤ (Measure.pi fun i => (ξ i).map Prod.fst) A *
        min 1 ((ENNReal.ofReal (2*r/Real.sqrt (2*Real.pi*Avar)))^d) := by
  classical
  let μ : Measure (Fin d → J → ℝ) := Measure.pi fun i => (ξ i).map Prod.fst
  let γ := gaussianCoordinateProduct d m v
  letI : IsProbabilityMeasure (gaussianCoordinateProduct d m v) := by
    unfold gaussianCoordinateProduct
    infer_instance
  let B := vectorCenteredBall d r
  let q := min (1:ℝ≥0∞) ((ENNReal.ofReal (2*r/Real.sqrt (2*Real.pi*Avar)))^d)
  let shift (p : (Fin d → J → ℝ) × (Fin d → ℝ)) (i : Fin d) :=
    p.2 i + a i (p.1 i)
  have hB : MeasurableSet B := vectorCenteredBall_measurable d r
  have hshift : Measurable shift := measurable_pi_lambda _ (fun i =>
    ((measurable_pi_apply i).comp measurable_snd).add
      ((a i).continuous.measurable.comp ((measurable_pi_apply i).comp measurable_fst)))
  let S := {p : (Fin d → J → ℝ) × (Fin d → ℝ) | p.1 ∈ A ∧ shift p ∈ B}
  have hS : MeasurableSet S := (measurable_fst hA).inter (hshift hB)
  have hp (i : Fin d) : Measurable (gaussianInnovationShear (a i)) :=
    (gaussianInnovationShear (a i)).continuous.measurable
  have hV : Measurable (vectorInnovationShear d a) :=
    splitCoordinatePairs_measurable.comp (measurable_pi_lambda _ (fun i => (hp i).comp (measurable_pi_apply i)))
  have hpre : vectorInnovationShear d a ⁻¹' S =
      {z | (fun i => (z i).1) ∈ A ∧ (fun i => (z i).2) ∈ B} := by
    ext z
    simp [S,shift,vectorInnovationShear,splitCoordinatePairs,gaussianInnovationShear_apply,sub_add_cancel]
  change _ ≤ μ A*q
  rw [← hpre,← Measure.map_apply hV hS,actual_vector_innovation_product d ξ a m v hs,
    Measure.prod_apply hS]
  calc
    _ ≤ ∫⁻ p, A.indicator (fun _ => q) p ∂μ := by
      refine lintegral_mono fun p => ?_
      by_cases hpa : p ∈ A
      · rw [Set.indicator_of_mem hpa]
        let mean : Fin d → ℝ := fun i => a i (p i)
        let e := fun y : Fin d → ℝ => fun i => y i+mean i
        have he : Measurable e := measurable_pi_lambda _ (fun i =>
          (measurable_pi_apply i).add_const _)
        have hsec : Prod.mk p ⁻¹' S = e ⁻¹' B := by ext y; simp [S,hpa,shift,e,mean]
        rw [hsec,← Measure.map_apply he hB,gaussian_vector_shift d m mean v]
        exact gaussian_product_euclidean_small_ball d _ v r Avar hr ha hv
      · rw [Set.indicator_of_notMem hpa]
        have hsec : Prod.mk p ⁻¹' S = ∅ := by ext y; simp [S,hpa]
        rw [hsec,measure_empty]
    _ = μ A*q := (lintegral_indicator_const hA q).trans (mul_comm _ _)

/-- Exact elementary reduction of the integrated Gaussian ball bound to
the power-law critical kernel, with the true radius 2ε. -/
theorem literal_critical_vector_ball_factor (d N : ℕ) (H c δ ε : ℝ)
    (hc : 0<c) (hδ : 0<δ) (hε : 0 ≤ ε) (hcrit : H*(d:ℝ) = (N:ℝ)) :
    min (1:ℝ≥0∞)
      ((ENNReal.ofReal (2*(2*ε)/Real.sqrt (2*Real.pi*(c*δ^(2*H)))))^d) =
    min 1 (ENNReal.ofReal ((4/Real.sqrt (2*Real.pi*c))^d*ε^d/δ^N)) := by
  have hpi : 0 < (2*Real.pi*c) := by positivity
  have hδH : 0 < δ^H := Real.rpow_pos_of_pos hδ _
  have hsr : Real.sqrt (δ^(2*H)) = δ^H := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hδ.le]
    congr 1
    ring
  have hs : Real.sqrt (2*Real.pi*(c*δ^(2*H))) =
      Real.sqrt (2*Real.pi*c)*δ^H := by
    rw [show 2*Real.pi*(c*δ^(2*H)) = (2*Real.pi*c)*(δ^(2*H)) by ring,
      Real.sqrt_mul hpi.le,hsr]
  have hp : (δ^H)^d = δ^N := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hδ.le,hcrit,Real.rpow_natCast]
  have he : 2*(2*ε)/(Real.sqrt (2*Real.pi*c)*δ^H) =
      ((4/Real.sqrt (2*Real.pi*c))*ε)/(δ^H) := by
    rw [div_mul_eq_div_div]
    ring
  rw [hs,he,← ENNReal.ofReal_pow (by positivity),div_pow,mul_pow,hp]

variable {I : Type} [Fintype I] {V : Type*} [NormedAddCommGroup V]

/-- One actual occupied-ball insertion of independent isotropic
Gaussian coordinates, under named classical scalar Pitt SLND and the
critical exponent. The dependent preceding-event condition remains
inside the probability calculation. The separation hypothesis is
enough for the a.e. distinct-tuples moment calculation. -/
theorem actual_anchored_vector_critical_ball_step (d N : ℕ)
    (ξ : Fin d → Measure (I → ℝ)) [∀ i, IsGaussian (ξ i)] (H c ε : ℝ)
    (hH : 0<H) (hc : 0<c) (hε : 0≤ε) (hcrit : H*(d:ℝ) = (N:ℝ))
    (hpitt : PittFiniteScalarSLND V H c)
    (t : I → V) (i₀ : I) (j : Option J → I)
    (hcov : ∀ k : Fin d, ∀ i l : I,
      cov[(fun x : I → ℝ => x i),(fun x : I → ℝ => x l); ξ k] =
        isotropicFBMCovariance H (t i) (t l))
    (hp : Injective (fun k : J => t (j (some k))-t i₀))
    (hp0 : ∀ k : J, t (j (some k))-t i₀ ≠ 0)
    (hδ : 0<literalAnchoredNearestPredecessor (fun i => t (j i)-t i₀))
    (A : Set (Fin d → J → ℝ)) (hA : MeasurableSet A) :
    let ν : Fin d → Measure ((J → ℝ) × ℝ) := fun k => actualAnchoredSplitLaw (ξ k) i₀ j
    let δ := literalAnchoredNearestPredecessor (fun i => t (j i)-t i₀)
    Measure.pi ν
      {z | (fun i => (z i).1) ∈ A ∧ (fun i => (z i).2) ∈ vectorCenteredBall d (2*ε)}
      ≤ (Measure.pi fun i => (ν i).map Prod.fst) A *
        min 1 (ENNReal.ofReal ((4/Real.sqrt (2*Real.pi*c))^d*ε^d/δ^N)) := by
  let ν (k : Fin d) := actualAnchoredSplitLaw (ξ k) i₀ j
  letI (k : Fin d) : IsGaussian (ν k) := actualAnchoredSplitLaw_gaussian (ξ k) i₀ j
  let a (k : Fin d) := finiteGaussianPredictor (actualGaussianNormalCoefficients (ν k))
  let R (k : Fin d) (z : (J → ℝ) × ℝ) : ℝ := z.2-a k z.1
  let m (k : Fin d) := ∫ z, R k z ∂(ν k)
  let v (k : Fin d) := (Var[R k;ν k]).toNNReal
  let δ := literalAnchoredNearestPredecessor (fun i => t (j i)-t i₀)
  have hsolved (k : Fin d) := actual_anchored_solved_gaussian_innovation_with_SLND
    (ξ k) H c hH hc hpitt t i₀ j (hcov k) hp hp0
  have hs (k : Fin d) : (ν k).map (gaussianInnovationShear (a k)) =
      ((ν k).map Prod.fst).prod (gaussianReal (m k) (v k)) := (hsolved k).1
  have hv (k : Fin d) : c*δ^(2*H) ≤ (v k:ℝ) := by
    change c*δ^(2*H) ≤ ((Var[R k;ν k]).toNNReal:ℝ)
    rw [Real.coe_toNNReal _ (variance_nonneg (R k) (ν k))]
    exact (hsolved k).2
  have hvar : 0<c*δ^(2*H) := mul_pos hc (Real.rpow_pos_of_pos hδ _)
  have he := actual_vector_gaussian_integrated_ball d ν a m v hs A hA (2*ε)
    (c*δ^(2*H)) (by positivity) hvar hv
  rw [literal_critical_vector_ball_factor d N H c δ ε hc hδ hε hcrit] at he
  exact he

end
end CriticalRange
