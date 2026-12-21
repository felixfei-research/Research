import CriticalRange.ActualFBMAnchorTransport
import CriticalRange.ActualFBMMixedCovarianceDecay

/-! Actual covariance decay for anchors of the original isotropic fBM
and any two finite weighted grid blocks. The covariance formula is taken
on the original sample measure, including different spatial coordinates
via the exact product law, rather than postulated for substitute blocks. -/

open Bornology Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators ProbabilityTheory Topology

namespace CriticalRange
noncomputable section

variable {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V] [NormedAddCommGroup V]
variable {d : ℕ}

def literalFBMCoordinate (x : Ω × V → EuclideanSpace ℝ (Fin d)) (t : V)
    (i : Fin d) (ω : Ω) : ℝ :=
  x (ω,t) i

def literalAnchoredFBMCoordinate (x : Ω × V → EuclideanSpace ℝ (Fin d)) (b t : V)
    (i : Fin d) : Ω → ℝ :=
  literalFBMCoordinate x (b+t) i - literalFBMCoordinate x b i

private theorem mixing_finite_eval_measurable {I : Type}
    {x : Ω × V → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) (t : I → V) :
    Measurable (literalFBMFiniteEval x t) := by
  exact measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j =>
    (PiLp.continuous_apply (2:ℝ≥0∞) (fun _ : Fin d => ℝ) i).measurable.comp
      (hx.comp (measurable_id.prodMk measurable_const))))

private theorem mixing_scalar_eval_measurable {I : Type}
    {x : Ω × V → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) (t : I → V) (i : Fin d) :
    Measurable (fun ω => literalFBMFiniteEval x t ω i) :=
  (measurable_pi_apply i).comp (mixing_finite_eval_measurable hx t)

private theorem mixing_coord_memLp {I : Type*} [Fintype I] {μ : Measure (I → ℝ)}
    [IsGaussian μ] (j : I) : MemLp (fun z : I → ℝ => z j) 2 μ :=
  IsGaussian.memLp_dual μ (ContinuousLinearMap.proj j) 2 (by norm_num)

theorem literal_fbm_coordinate_memLp (P : Measure Ω)
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (H : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H) (p : V) (i : Fin d) :
    MemLp (literalFBMCoordinate x p i) 2 P := by
  let τ : Unit → V := fun _ => p
  let ξ := literalFBMScalarFiniteLaw P x τ i
  letI : IsGaussian ξ := law.gaussian τ i
  have h := (mixing_coord_memLp (μ:=ξ) ()).comp_of_map
    (mixing_scalar_eval_measurable hx τ i).aemeasurable
  exact h

/-- The covariance of two true evaluations. Unequal spatial coordinates
vanish by the specified actual product law, not a separately assumed
asymptotic independence premise. -/
theorem literal_fbm_eval_covariance (P : Measure Ω)
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (H : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (p q : V) (i j : Fin d) :
    cov[literalFBMCoordinate x p i, literalFBMCoordinate x q j;P] =
      if i=j then isotropicFBMCovariance H p q else 0 := by
  let τ : Bool → V := fun u => if u then q else p
  let ξ := literalFBMScalarFiniteLaw P x τ
  letI (i : Fin d) : IsGaussian (ξ i) := law.gaussian τ i
  by_cases hij : i=j
  · subst j
    rw [if_pos rfl]
    have h := covariance_map_fun (μ:=P)
      (measurable_pi_apply (false : Bool)).aestronglyMeasurable
      (measurable_pi_apply (true : Bool)).aestronglyMeasurable
      (mixing_scalar_eval_measurable hx τ i).aemeasurable
    change cov[(fun z : Bool → ℝ => z false),(fun z : Bool → ℝ => z true);ξ i] =
      cov[literalFBMCoordinate x p i,literalFBMCoordinate x q i;P] at h
    exact h.symm.trans (law.covariance τ i false true)
  · rw [if_neg hij]
    let f : (Fin d → Bool → ℝ) → ℝ := fun z => z i false
    let g : (Fin d → Bool → ℝ) → ℝ := fun z => z j true
    have hf : Measurable f := (measurable_pi_apply _).comp (measurable_pi_apply _)
    have hg : Measurable g := (measurable_pi_apply _).comp (measurable_pi_apply _)
    have hInd : iIndepFun (fun (i : Fin d) (z : Fin d → Bool → ℝ) => z i) (Measure.pi ξ) :=
      iIndepFun_pi (μ:=ξ) (fun _ => measurable_id.aemeasurable)
    have hfg : IndepFun f g (Measure.pi ξ) :=
      (hInd.indepFun hij).comp (measurable_pi_apply false) (measurable_pi_apply true)
    have hL (i : Fin d) (u : Bool) :
        MemLp (fun z : Fin d → Bool → ℝ => z i u) 2 (Measure.pi ξ) :=
      (mixing_coord_memLp (μ:=ξ i) u).comp_measurePreserving (measurePreserving_eval ξ i)
    have hcov := covariance_map_fun (μ:=P) hf.aestronglyMeasurable hg.aestronglyMeasurable
      (mixing_finite_eval_measurable hx τ).aemeasurable
    rw [law.coordinateProduct τ] at hcov
    change cov[f,g;Measure.pi ξ] = cov[literalFBMCoordinate x p i,literalFBMCoordinate x q j;P]
      at hcov
    exact hcov.symm.trans (hfg.covariance_eq_zero (hL i false) (hL j true))

theorem literal_fbm_anchored_coordinate_memLp (P : Measure Ω)
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (H : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H) (b s : V) (i : Fin d) :
    MemLp (literalAnchoredFBMCoordinate x b s i) 2 P :=
  (literal_fbm_coordinate_memLp P x hx H law (b+s) i).sub
    (literal_fbm_coordinate_memLp P x hx H law b i)

def isotropicAnchoredCrossCovariance (H : ℝ) (k s t : V) : ℝ :=
  (‖k+t‖^(2*H) + ‖k+(-s)‖^(2*H) - ‖k+(t+(-s))‖^(2*H) - ‖k‖^(2*H))/2

/-- Exact cross covariance, including both actual arbitrary anchors. -/
theorem literal_fbm_anchored_coordinate_covariance (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (H : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (b c s t : V) (i j : Fin d) :
    cov[literalAnchoredFBMCoordinate x b s i,literalAnchoredFBMCoordinate x c t j;P] =
      if i=j then isotropicAnchoredCrossCovariance H (c-b) s t else 0 := by
  have hi : MemLp (literalFBMCoordinate x (b+s) i) 2 P :=
    literal_fbm_coordinate_memLp P x hx H law (b+s) i
  have hi₀ : MemLp (literalFBMCoordinate x b i) 2 P :=
    literal_fbm_coordinate_memLp P x hx H law b i
  have hj : MemLp (literalFBMCoordinate x (c+t) j) 2 P :=
    literal_fbm_coordinate_memLp P x hx H law (c+t) j
  have hj₀ : MemLp (literalFBMCoordinate x c j) 2 P :=
    literal_fbm_coordinate_memLp P x hx H law c j
  unfold literalAnchoredFBMCoordinate
  rw [covariance_sub_left hi hi₀ (hj.sub hj₀), covariance_sub_right hi hj hj₀,
    covariance_sub_right hi₀ hj hj₀]
  simp only [literal_fbm_eval_covariance P x hx H law]
  split_ifs
  · have hst : b+s-(c+t) = -((c-b)+(t+(-s))) := by abel
    have hs : b+s-c = -((c-b)+(-s)) := by abel
    have ht : b-(c+t) = -((c-b)+t) := by abel
    have htc : b-c = -(c-b) := by abel
    simp only [isotropicFBMCovariance,isotropicAnchoredCrossCovariance,hst,hs,ht,htc,norm_neg]
    ring
  · ring

variable [InnerProductSpace ℝ V]

theorem literal_fbm_anchored_coordinate_covariance_tendsto (P : Measure Ω)
    [IsProbabilityMeasure P] (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (H : ℝ) (hH : H<1) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (b s t : V) (i j : Fin d) :
    Tendsto (fun k : V => cov[literalAnchoredFBMCoordinate x b s i,
      literalAnchoredFBMCoordinate x (b+k) t j;P]) (cobounded V) (𝓝 0) := by
  have heq (k : V) : b+k-b=k := by abel
  simp_rw [literal_fbm_anchored_coordinate_covariance P x hx H law, heq]
  by_cases hij : i=j
  · simp only [hij, if_true, isotropicAnchoredCrossCovariance]
    have h := (isotropic_radial_mixed_difference_tendsto H hH t (-s)).div_const 2
    simpa only [zero_div] using h
  · simp only [hij, if_false]
    exact tendsto_const_nhds

/-- Literal real character argument on one anchored finite fBM grid. -/
def literalAnchoredFBMGridLinear {I : Type*} [Fintype I]
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (b : V) (t : I → V)
    (a : Fin d × I → ℝ) (ω : Ω) : ℝ :=
  ∑ ji : Fin d × I, a ji * literalAnchoredFBMCoordinate x b (t ji.2) ji.1 ω

/-- The cross covariance of arbitrary two actual anchored weighted blocks
tends to zero, with no nonsingularity requirement on the grids. -/
theorem literal_fbm_anchored_grid_covariance_tendsto {I J : Type*} [Fintype I] [Fintype J]
    (P : Measure Ω) [IsProbabilityMeasure P] (x : Ω × V → EuclideanSpace ℝ (Fin d))
    (hx : Measurable x) (H : ℝ) (hH : H<1) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (b : V) (s : I → V) (t : J → V) (a : Fin d × I → ℝ) (q : Fin d × J → ℝ) :
    Tendsto (fun k : V => cov[literalAnchoredFBMGridLinear x b s a,
      literalAnchoredFBMGridLinear x (b+k) t q;P]) (cobounded V) (𝓝 0) := by
  have hmemS (ji : Fin d × I) :
      MemLp (fun ω => a ji * literalAnchoredFBMCoordinate x b (s ji.2) ji.1 ω) 2 P :=
    (literal_fbm_anchored_coordinate_memLp P x hx H law b (s ji.2) ji.1).const_mul (a ji)
  have hmemT (k : V) (ji : Fin d × J) :
      MemLp (fun ω => q ji * literalAnchoredFBMCoordinate x (b+k) (t ji.2) ji.1 ω) 2 P :=
    (literal_fbm_anchored_coordinate_memLp P x hx H law (b+k) (t ji.2) ji.1).const_mul (q ji)
  have hcov (k : V) : cov[literalAnchoredFBMGridLinear x b s a,
      literalAnchoredFBMGridLinear x (b+k) t q;P] =
      ∑ ji : Fin d × I, ∑ lj : Fin d × J, a ji * (q lj *
        cov[literalAnchoredFBMCoordinate x b (s ji.2) ji.1,
          literalAnchoredFBMCoordinate x (b+k) (t lj.2) lj.1;P]) := by
    unfold literalAnchoredFBMGridLinear
    rw [covariance_fun_sum_fun_sum hmemS (hmemT k)]
    refine Finset.sum_congr rfl fun ji _ => Finset.sum_congr rfl fun lj _ => ?_
    rw [covariance_mul_left, covariance_mul_right]
  simp_rw [hcov]
  have hsmall (ji : Fin d × I) (lj : Fin d × J) :
      Tendsto (fun k : V => a ji * (q lj * cov[literalAnchoredFBMCoordinate x b (s ji.2) ji.1,
        literalAnchoredFBMCoordinate x (b+k) (t lj.2) lj.1;P])) (cobounded V) (𝓝 0) := by
    have h := literal_fbm_anchored_coordinate_covariance_tendsto P x hx H hH law b
      (s ji.2) (t lj.2) ji.1 lj.1
    simpa only [mul_zero] using (tendsto_const_nhds (x:=a ji)).mul
      ((tendsto_const_nhds (x:=q lj)).mul h)
  have hInner (ji : Fin d × I) :
      Tendsto (fun k : V => ∑ lj : Fin d × J, a ji * (q lj *
        cov[literalAnchoredFBMCoordinate x b (s ji.2) ji.1,
          literalAnchoredFBMCoordinate x (b+k) (t lj.2) lj.1;P]))
        (cobounded V) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finset_sum Finset.univ (fun lj _ => hsmall ji lj))
  simpa only [Finset.sum_const_zero] using
    (tendsto_finset_sum Finset.univ (fun ji _ => hInner ji))

end
end CriticalRange
