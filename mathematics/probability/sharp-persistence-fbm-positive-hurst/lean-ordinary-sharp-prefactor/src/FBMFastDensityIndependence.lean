import FBMOrthonormalGaussian
import FBMFastPairLaw

/-!
All (rather than one) true fast endpoint modes are independent in the
±-diagonal coordinate system. The standardized reference coordinates
are realized on the same underlying isonormal probability space.
-/

noncomputable section
set_option maxHeartbeats 650000
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

abbrev FastDiagonalIndex := Bool × Channel

def fastDiagVector (H : PositiveHurst) (s : ℝ) (k : FastDiagonalIndex) : WhiteChannels :=
  if k.1 then fastEndpointPlus H k.2.1 k.2.2 s
  else fastEndpointMinus H k.2.1 k.2.2 s

def fastDiagVariance (H : PositiveHurst) (s : ℝ) (k : FastDiagonalIndex) : ℝ :=
  if k.1 then 1+fastEndpointR H s k.2.2 else 1-fastEndpointR H s k.2.2

theorem fastDiagVariance_pos (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (k : FastDiagonalIndex) : 0 < fastDiagVariance H s k := by
  rcases k with ⟨e,⟨i,n⟩⟩
  cases e
  · exact sub_pos.mpr (fastEndpointR_lt_one H hs n)
  · exact add_pos zero_lt_one (fastEndpointR_pos H s n)

theorem fastDiagVector_norm_sq (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s)
    (k : FastDiagonalIndex) : ‖fastDiagVector H s k‖^2 = fastDiagVariance H s k := by
  rcases k with ⟨e,⟨i,n⟩⟩
  cases e
  · exact (fastEndpoint_diagonal_exact H i n hs).2.1
  · exact (fastEndpoint_diagonal_exact H i n hs).1

theorem fastDiagVector_orthogonal (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s)
    {k l : FastDiagonalIndex} (h : k ≠ l) :
    ⟪fastDiagVector H s k, fastDiagVector H s l⟫_ℝ = 0 := by
  rcases k with ⟨ek,⟨i,n⟩⟩
  rcases l with ⟨el,⟨j,m⟩⟩
  by_cases hc : (i,n) = (j,m)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hc
    have ho := (fastEndpoint_diagonal_exact H i n hs).2.2
    cases ek <;> cases el
    · exact (h rfl).elim
    · exact (real_inner_comm (fastEndpointPlus H i n s) (fastEndpointMinus H i n s)).trans ho
    · exact ho
    · exact (h rfl).elim
  · have hz (t u : ℝ) : ⟪aggregateFast H i n t,aggregateFast H j m u⟫_ℝ = 0 := by
      rw [aggregateFast_cov,if_neg hc]
    cases ek <;> cases el <;>
      simp [fastDiagVector,fastEndpointPlus,fastEndpointMinus,real_inner_smul_left,
        real_inner_smul_right,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,hz]

def fastDiagNormalized (H : PositiveHurst) (s : ℝ) (k : FastDiagonalIndex) : WhiteChannels :=
  (Real.sqrt (fastDiagVariance H s k))⁻¹ • fastDiagVector H s k

theorem fastDiagNormalized_orthonormal (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    Orthonormal ℝ (fastDiagNormalized H s) := by
  constructor
  · intro k
    have hnorm : ‖fastDiagVector H s k‖ = Real.sqrt (fastDiagVariance H s k) := by
      rw [← fastDiagVector_norm_sq H hs.le k, Real.sqrt_sq (norm_nonneg _)]
    have hv := Real.sqrt_pos.2 (fastDiagVariance_pos H hs k)
    unfold fastDiagNormalized
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hv.le),hnorm,inv_mul_cancel₀ hv.ne']
  · intro k l h
    unfold fastDiagNormalized
    simp [real_inner_smul_left,real_inner_smul_right,fastDiagVector_orthogonal H hs.le h]

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)

def fastGaussianReference (H : PositiveHurst) (s : ℝ) (k : FastDiagonalIndex) : Ω → ℝ :=
  isonormalSample μ G b (fastDiagNormalized H s k)

def fastGaussianDiagonal (H : PositiveHurst) (s : ℝ) (k : FastDiagonalIndex) : Ω → ℝ :=
  isonormalSample μ G b (fastDiagVector H s k)

theorem fastGaussianReference_indep [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    iIndepFun (fastGaussianReference μ G b H s) μ :=
  isonormal_orthonormal_iIndep μ G b (fastDiagNormalized_orthonormal H hs)

theorem fastGaussianReference_law [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (k : FastDiagonalIndex) :
    μ.map (fastGaussianReference μ G b H s k) = gaussianReal 0 1 := by
  rw [fastGaussianReference, isonormalSample_law, (fastDiagNormalized_orthonormal H hs).norm_eq_one]
  norm_num

theorem ae_fastGaussianDiagonal_scale (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (k : FastDiagonalIndex) :
    fastGaussianDiagonal μ G b H s k =ᵐ[μ]
      fun ω ↦ Real.sqrt (fastDiagVariance H s k)*fastGaussianReference μ G b H s k ω := by
  let u := fastDiagVector H s k
  let v := fastDiagNormalized H s k
  let c := Real.sqrt (fastDiagVariance H s k)
  have hv : c • v = u := by
    change c • (c⁻¹ • u) = u
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (fastDiagVariance_pos H hs k)).ne', one_smul]
  have he : isonormalSample μ G b u =ᵐ[μ]
      ((c • latentWhiteRealization μ G b v : Lp ℝ 2 μ) : Ω → ℝ) := by
    rw [← map_smul, hv]
    exact ae_isonormalSample μ G b u
  filter_upwards [he, Lp.coeFn_smul c (latentWhiteRealization μ G b v),
    (ae_isonormalSample μ G b v).symm] with ω h1 h2 h3
  have hx := h1.trans h2
  simp only [Pi.smul_apply,smul_eq_mul] at hx
  exact hx.trans (congrArg (fun x : ℝ ↦ c*x) h3)

theorem fastGaussianDiagonal_indep [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    iIndepFun (fastGaussianDiagonal μ G b H s) μ := by
  let F (i : FastDiagonalIndex) (x : ℝ) := Real.sqrt (fastDiagVariance H s i)*x
  have h := (fastGaussianReference_indep μ G b H hs).comp F (fun _ ↦ measurable_id'.const_mul _)
  exact h.congr (fun i ↦ (ae_fastGaussianDiagonal_scale μ G b H hs i).symm)

#print axioms fastDiagNormalized_orthonormal
#print axioms fastGaussianReference_indep
#print axioms fastGaussianDiagonal_indep

end PositiveHurstFBM
