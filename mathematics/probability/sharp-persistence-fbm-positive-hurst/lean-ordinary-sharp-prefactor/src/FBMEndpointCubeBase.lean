import FBMEndpointReferenceGeometry
import FBMRegressionBaseProduct
import FBMChronologicalIndependence

/-!
The actual normalized regression base is an invertible measurable
recoding of all unnormalized diagonal fast modes and the independent
old slow heads. This identifies the actual base measure used when
joining the two new slow conditional likelihoods.
-/

noncomputable section
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

def regressionFastRoot (H : PositiveHurst) (s : ℝ) (k : Channel) : ℝ :=
  Real.sqrt (1-(fastEndpointR H s k.2)^2)

theorem regressionFastRoot_pos (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (k : Channel) :
    0 < regressionFastRoot H s k := by
  apply Real.sqrt_pos.2
  have hr := fastEndpointR_pos H s k.2
  have hr' := fastEndpointR_lt_one H hs k.2
  exact sub_pos.2 (by simpa only [one_pow] using (sq_lt_sq₀ hr.le zero_le_one).2 hr')

def regressionBaseToDiagonal (H : PositiveHurst) (s : ℝ) (x : RegressionSample) :
    FastCoordinateSpace × (Bool → ℝ) :=
  (fun (e,k) ↦ endpointFastDiag e
    (regressionFastRoot H s k*x (.inr k) + fastEndpointR H s k.2*x (.inl (.inr k)))
    (x (.inl (.inr k))), fun i ↦ x (.inl (.inl i)))

theorem measurable_regressionBaseToDiagonal (H : PositiveHurst) (s : ℝ) :
    Measurable (regressionBaseToDiagonal H s) := by
  have hFast (j : FastDiagonalIndex) : Measurable (fun x : RegressionSample ↦
      endpointFastDiag j.1 (regressionFastRoot H s j.2*x (.inr j.2) +
        fastEndpointR H s j.2.2*x (.inl (.inr j.2))) (x (.inl (.inr j.2)))) := by
    have h₁ : Measurable (fun x : RegressionSample ↦ x (.inr j.2)) := measurable_pi_apply _
    have h₂ : Measurable (fun x : RegressionSample ↦ x (.inl (.inr j.2))) := measurable_pi_apply _
    have hPair : Measurable (fun x : RegressionSample ↦
        (regressionFastRoot H s j.2*x (.inr j.2) + fastEndpointR H s j.2.2*x (.inl (.inr j.2)),
          x (.inl (.inr j.2)))) := ((h₁.const_mul _).add (h₂.const_mul _)).prodMk h₂
    exact (measurable_endpointFastDiag j.1).comp hPair
  have hHead (i : Bool) : Measurable (fun x : RegressionSample ↦ x (.inl (.inl i))) :=
    measurable_pi_apply (Sum.inl (Sum.inl i))
  exact (measurable_pi_iff.mpr hFast).prodMk (measurable_pi_iff.mpr hHead)

private theorem regression_fast_sub_cancel (r q a b : ℝ) (hq : q ≠ 0) :
    (a-r*b)/q*q+r*b = a := by field_simp [hq] <;> ring

theorem regressionBaseToDiagonal_left_inv (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    Function.LeftInverse (regressionBaseToDiagonal H s) (diagonalRegressionBase H s) := by
  rintro ⟨d,h⟩
  apply Prod.ext
  · funext j
    rcases j with ⟨e,k⟩
    let a := endpointFastDiag true (d (true,k)) (d (false,k))
    let b := endpointFastDiag false (d (true,k)) (d (false,k))
    let q := regressionFastRoot H s k
    let r := fastEndpointR H s k.2
    change endpointFastDiag e (q * ((a-r*b)/q) + r*b) b = d (e,k)
    rw [mul_comm q,regression_fast_sub_cancel _ _ _ _ (regressionFastRoot_pos H hs k).ne']
    unfold a b
    rw [endpointFastDiag_undo]
    cases e <;> rfl
  · rfl

theorem regressionBaseToDiagonal_right_inv (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    Function.RightInverse (regressionBaseToDiagonal H s) (diagonalRegressionBase H s) := by
  intro x
  funext j
  rcases j with ((i|k)|k)
  · rfl
  · change endpointFastDiag false (endpointFastDiag true _ _) (endpointFastDiag false _ _) = _
    simp only [endpointFastDiag_undo,Bool.false_eq_true,if_false]
  · let q := regressionFastRoot H s k
    let r := fastEndpointR H s k.2
    let a := q * x (.inr k) + r*x (.inl (.inr k))
    let b := x (.inl (.inr k))
    change (endpointFastDiag true (endpointFastDiag true a b) (endpointFastDiag false a b) -
      r*endpointFastDiag false (endpointFastDiag true a b) (endpointFastDiag false a b))/q =
      x (.inr k)
    simp only [endpointFastDiag_undo,if_true,Bool.false_eq_true,if_false]
    unfold a b
    rw [add_sub_cancel_right,mul_comm q,mul_div_cancel_right₀ _ (regressionFastRoot_pos H hs k).ne']

def regressionDiagonalEquiv (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    (FastCoordinateSpace × (Bool → ℝ)) ≃ᵐ RegressionSample where
  toFun := diagonalRegressionBase H s
  invFun := regressionBaseToDiagonal H s
  left_inv := regressionBaseToDiagonal_left_inv H hs
  right_inv := regressionBaseToDiagonal_right_inv H hs
  measurable_toFun := measurable_diagonalRegressionBase H s
  measurable_invFun := measurable_regressionBaseToDiagonal H s

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

def actualEndpointCubeBase (H : PositiveHurst) (s : ℝ) (ω : Ω) :
    FastCoordinateSpace × (Bool → ℝ) :=
  (fastEndpointActualMap μ G b H s ω,actualSlowHeadSample μ G b H 0 ω)

theorem measurable_actualEndpointCubeBase (H : PositiveHurst) (s : ℝ) :
    Measurable (actualEndpointCubeBase μ G b H s) :=
  (measurable_fastEndpointActualMap μ G b H s).prodMk
    (measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _)

private theorem ae_backwardUnit_recode (H : PositiveHurst) (s : ℝ) (k : Channel) :
    isonormalSample μ G b (fastBackwardUnit H s k) =ᵐ[μ] (fun ω ↦
      (isonormalSample μ G b (aggregateFast H k.1 k.2 0) ω -
        fastEndpointR H s k.2*isonormalSample μ G b (aggregateFast H k.1 k.2 s) ω) /
          regressionFastRoot H s k) := by
  let x := aggregateFast H k.1 k.2 0
  let y := aggregateFast H k.1 k.2 s
  let a := fastEndpointR H s k.2
  let c := (regressionFastRoot H s k)⁻¹
  let A := latentWhiteRealization μ G b
  have h : isonormalSample μ G b (fastBackwardUnit H s k) =ᵐ[μ] 
      (c • (A x-a • A y) : Lp ℝ 2 μ) := by
    change isonormalSample μ G b (c • (x-a • y)) =ᵐ[μ] _
    simpa only [map_smul,map_sub] using ae_isonormalSample μ G b (c • (x-a • y))
  filter_upwards [h,Lp.coeFn_smul c (A x-a • A y),Lp.coeFn_sub (A x) (a • A y),
    Lp.coeFn_smul a (A y),(ae_isonormalSample μ G b x).symm,(ae_isonormalSample μ G b y).symm]
    with ω h1 h2 h3 h4 hx hy
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at h2 h3 h4
  rw [h1,h2,h3,h4,hx,hy]
  change c*(isonormalSample μ G b x ω-a*isonormalSample μ G b y ω) =
    (isonormalSample μ G b x ω-a*isonormalSample μ G b y ω)/(regressionFastRoot H s k)
  rw [div_eq_mul_inv,mul_comm c] <;> rfl

theorem ae_actualEndpointCubeBase_recode (H : PositiveHurst) (s : ℝ) :
    diagonalRegressionBase H s ∘ actualEndpointCubeBase μ G b H s =ᵐ[μ]
      regressionBaseSample μ G b H s := by
  have hB (k : Channel) := ae_backwardUnit_recode μ G b H s k
  filter_upwards [ae_actual_rawEndpointToCube μ G b H s,ae_all_iff.mpr hB] with ω hω hback
  have hFast := congrArg Prod.fst hω
  have hState (e : Bool) (k : Channel) :
      fastEndpointActualMap μ G b H s ω (e,k) =
        endpointFastDiag e (isonormalSample μ G b (aggregateFast H k.1 k.2 0) ω)
          (isonormalSample μ G b (aggregateFast H k.1 k.2 s) ω) :=
    (congrFun hFast (e,k)).symm
  funext j
  rcases j with ((i|k)|k)
  · rfl
  · change endpointFastDiag false (fastEndpointActualMap μ G b H s ω (true,k))
      (fastEndpointActualMap μ G b H s ω (false,k)) = _
    rw [hState true k,hState false k,endpointFastDiag_undo]
    rfl
  · change (endpointFastDiag true (fastEndpointActualMap μ G b H s ω (true,k))
      (fastEndpointActualMap μ G b H s ω (false,k)) - fastEndpointR H s k.2 *
      endpointFastDiag false (fastEndpointActualMap μ G b H s ω (true,k))
        (fastEndpointActualMap μ G b H s ω (false,k))) / (regressionFastRoot H s k) =
        isonormalSample μ G b (fastBackwardUnit H s k) ω
    rw [hState true k,hState false k,endpointFastDiag_undo,endpointFastDiag_undo]
    exact (hback k).symm

theorem actualEndpointCubeBase_product (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    μ.map (actualEndpointCubeBase μ G b H s) =
      (fastEndpointActualLaw μ G b H s).prod independentSlowNormals := by
  have hCross (k : FastDiagonalIndex) (i : Bool) :
      ⟪fastDiagVector H s k,aggregateU H i 0⟫_ℝ = 0 := by
    rcases k with ⟨e,j,n⟩
    have h0 : ⟪aggregateFast H j n 0,aggregateU H i 0⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (aggregateU_fast_zero_later H i j n (t := 0) (s := 0) le_rfl)
    have hs0 : ⟪aggregateFast H j n s,aggregateU H i 0⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (aggregateU_fast_zero_later H i j n hs.le)
    cases e <;> simp [fastDiagVector,fastEndpointPlus,fastEndpointMinus,real_inner_smul_left,
      inner_add_left,inner_sub_left,h0,hs0]
  have hProd := white_orthogonal_family_product μ G b (fastDiagVector H s)
    (fun i : Bool ↦ aggregateU H i 0) hCross
  have hSlow : μ.map (actualSlowHeadSample μ G b H 0) = independentSlowNormals := by
    have hO : Orthonormal ℝ (fun i : Bool ↦ aggregateU H i 0) := by
      rw [orthonormal_iff_ite]
      intro i j
      simpa using aggregateU_cov H i j (s := 0) le_rfl
    exact isonormal_orthonormal_finite_product μ G b hO
  change μ.map (actualEndpointCubeBase μ G b H s) =
    (fastEndpointActualLaw μ G b H s).prod independentSlowNormals
  rw [← hSlow]
  exact hProd

theorem regressionBaseLaw_eq_actualCube_recode (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    regressionBaseLaw μ G b H s =
      ((fastEndpointActualLaw μ G b H s).prod independentSlowNormals).map
        (diagonalRegressionBase H s) := by
  rw [← actualEndpointCubeBase_product μ G b H hs,Measure.map_map (measurable_diagonalRegressionBase H s)
    (measurable_actualEndpointCubeBase μ G b H s),Measure.map_congr (ae_actualEndpointCubeBase_recode μ G b H s)]
  rfl

#print axioms regressionDiagonalEquiv
#print axioms ae_actualEndpointCubeBase_recode
#print axioms regressionBaseLaw_eq_actualCube_recode

end PositiveHurstFBM
