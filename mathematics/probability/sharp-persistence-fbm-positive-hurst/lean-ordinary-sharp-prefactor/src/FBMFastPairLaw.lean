import FBMFastLikelihood
import FBMBridgeResample

/-!
Exact two-time laws of the actual fast endpoint pair. The orthogonal
± observations are expressed in the existing causal Gaussian model;
their density is relative to the two independent standard normals in
the same coordinates. No conditional kernel is an input.
-/

noncomputable section
set_option maxHeartbeats 750000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)

private theorem isonormalSample_ae_zero :
    isonormalSample μ G b 0 =ᵐ[μ] (fun _ ↦ 0) := by
  have h := ae_isonormalSample μ G b (0 : WhiteChannels)
  rw [map_zero] at h
  exact h.trans (Lp.coeFn_zero ℝ 2 μ)

private def readPair (f : Bool → ℝ) : ℝ × ℝ := (f true, f false)

private theorem measurable_readPair : Measurable readPair :=
  (measurable_pi_apply true).prodMk (measurable_pi_apply false)

/-- Two orthogonal white kernel vectors give independent scalar normal laws.
The use of the independent rank-one replacement is justified by the
proved joint-law theorem, not by assuming independence of the originals. -/
theorem isonormal_orthogonal_pair_law [IsCountablyGenerated (atTop : Filter (Finset I))]
    {u v : WhiteChannels} (hu : u ≠ 0) (hov : ⟪v,u⟫_ℝ = 0) :
    μ.map (fun ω ↦ (isonormalSample μ G b u ω, isonormalSample μ G b v ω)) =
      (gaussianReal 0 ⟨‖u‖^2,sq_nonneg _⟩).prod (gaussianReal 0 ⟨‖v‖^2,sq_nonneg _⟩) := by
  let L : Bool → WhiteChannels := fun i ↦ if i then u else v
  let γ := gaussianReal 0 1
  let P := bridgeGaussianProduct μ
  have hj := resampledBridge_joint_law μ G b u hu L
  have hPair : P.map (fun ω ↦ (resampledBridge μ G b u u ω, resampledBridge μ G b u v ω)) =
      μ.map (fun ω ↦ (isonormalSample μ G b u ω, isonormalSample μ G b v ω)) := by
    have hA : Measurable (fun ω i ↦ resampledBridge μ G b u (L i) ω) :=
      measurable_pi_iff.mpr (fun i ↦ measurable_resampledBridge μ G b u (L i))
    have hB : Measurable (fun ω i ↦ isonormalSample μ G b (L i) ω) :=
      measurable_pi_iff.mpr (fun i ↦ measurable_isonormalSample μ G b (L i))
    have hM := congrArg (Measure.map readPair) hj
    rw [Measure.map_map measurable_readPair hA,Measure.map_map measurable_readPair hB] at hM
    exact hM
  have hN : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hc : bridgeCoeff u u = ‖u‖ := by
    change ⟪u,u⟫_ℝ/‖u‖ = _
    rw [real_inner_self_eq_norm_sq]
    field_simp [hN]
  have hr : bridgeResidual u u = 0 := by
    change u - (bridgeCoeff u u/‖u‖) • u = 0
    simp [hc,hN]
  let X : Ω × ℝ → ℝ := fun ω ↦ ‖u‖*ω.2
  let Y : Ω × ℝ → ℝ := fun ω ↦ isonormalSample μ G b v ω.1
  have hLift := (measurePreserving_fst (μ := μ) (ν := γ)).quasiMeasurePreserving.ae_eq_comp
    (isonormalSample_ae_zero μ G b)
  have hEq : (fun ω ↦ (resampledBridge μ G b u u ω,resampledBridge μ G b u v ω)) =ᵐ[P]
      (fun ω ↦ (X ω,Y ω)) := by
    filter_upwards [hLift] with ω hω
    change isonormalSample μ G b 0 ω.1 = 0 at hω
    have he : resampledBridge μ G b u u ω = X ω := by
      rw [resampledBridge,hr,hc,hω,zero_add] <;> rfl
    rw [he,resampledBridge_invisible μ G b u v hov ω] <;> rfl
  rw [← hPair, Measure.map_congr hEq]
  have hXm : Measurable X := measurable_snd.const_mul _
  have hYm : Measurable Y := (measurable_isonormalSample μ G b v).comp measurable_fst
  have hInd : IndepFun X Y P :=
    (indepFun_prod (ν := γ) (measurable_isonormalSample μ G b v) (measurable_id'.const_mul ‖u‖)).symm
  rw [(indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).mp hInd]
  have hXlaw : P.map X = gaussianReal 0 ⟨‖u‖^2,sq_nonneg _⟩ := by
    change (μ.prod γ).map ((fun x ↦ ‖u‖*x) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_id'.const_mul _) measurable_snd, Measure.map_snd_prod,
      measure_univ,one_smul]
    simpa only [γ,mul_zero,mul_one] using gaussianReal_map_const_mul (μ := 0) (v := 1) ‖u‖
  have hYlaw : P.map Y = gaussianReal 0 ⟨‖v‖^2,sq_nonneg _⟩ := by
    change (μ.prod γ).map (isonormalSample μ G b v ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_isonormalSample μ G b v) measurable_fst,Measure.map_fst_prod,
      measure_univ,one_smul]
    exact isonormalSample_law μ G b v
  rw [hXlaw,hYlaw]

def fastEndpointDiagonalSample (H : PositiveHurst) (i : Bool) (n : ℕ) (s : ℝ) (ω : Ω) : ℝ × ℝ :=
  (isonormalSample μ G b (fastEndpointPlus H i n s) ω,
    isonormalSample μ G b (fastEndpointMinus H i n s) ω)

theorem fastEndpoint_diagonal_sample_density [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) (i : Bool) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    μ.map (fastEndpointDiagonalSample μ G b H i n s) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity
         (fun z ↦ ENNReal.ofReal (fastEndpointDiagonalLikelihood H s n z)) := by
  obtain ⟨hp,hm,ho⟩ := fastEndpoint_diagonal_exact H i n hs.le
  have hr₁ := fastEndpointR_pos H s n
  have hr₂ := fastEndpointR_lt_one H hs n
  have hu : fastEndpointPlus H i n s ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at hp
    linarith
  have hL := isonormal_orthogonal_pair_law μ G b hu
    ((real_inner_comm (fastEndpointPlus H i n s) (fastEndpointMinus H i n s)).trans ho)
  change μ.map (fastEndpointDiagonalSample μ G b H i n s) = _ at hL
  rw [hL]
  have hp' : (⟨‖fastEndpointPlus H i n s‖^2,sq_nonneg _⟩ : ℝ≥0) =
      ⟨1+fastEndpointR H s n,by linarith⟩ := Subtype.ext hp
  have hm' : (⟨‖fastEndpointMinus H i n s‖^2,sq_nonneg _⟩ : ℝ≥0) =
      ⟨1-fastEndpointR H s n,by linarith⟩ := Subtype.ext hm
  rw [hp',hm']
  exact (endpointPairDiagonalLikelihood_withDensity
    (r := fastEndpointR H s n) ⟨(by norm_num : (-1 : ℝ) < 0).trans hr₁,hr₂⟩).symm

#print axioms isonormal_orthogonal_pair_law
#print axioms fastEndpoint_diagonal_sample_density

end PositiveHurstFBM
