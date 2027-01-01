import RobinBoundedPrimitive
import RobinBoundedThinResidual
import RobinBoundedThinCoeffLimit
import RobinAmbientWeightedStrong
import RobinAmbientPartialWeak
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1700000
theorem bounded_thin_limit_axial_equation (D : ℕ→DiameterAlignedBody) (K A : Region 2)
    (hDA : ∀ n,(boundedThinRegion (D n)).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (hHaus : Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (D n)).carrier) (closure K.carrier)) atTop (𝓝 0))
    (β E : ℕ→ℝ) {b E₀ B M : ℝ} (hB : 0≤B) (hβ : ∀ n,0≤β n)
    (hRatio : ∀ n,β n/alignedThickness (D n)≤B)
    (hRatioLim : Tendsto (fun n=>β n/alignedThickness (D n)) atTop (𝓝 b))
    (hThin : Tendsto (fun n=>alignedThickness (D n)) atTop (𝓝 0))
    (hE : ∀ n,E n≤M) (hELim : Tendsto E atTop (𝓝 E₀))
    (u : ∀ n,H1 (alignedRobinRegion (D n))) (hu : ∀ n,WeakRobinEigen (alignedRobinCentered (D n)) (β n) (E n) (u n))
    (hm : ∀ n,‖H1Mass (alignedRobinRegion (D n)) (u n)‖=1)
    (w : H1 K) (v : BulkGraph A.carrier) (hW : ambientRestrictGraph K A hKA v=w.val)
    {C₀ : ℝ} (hC₀ : 0≤C₀) (hN : ∀ n,‖boundedThinLift (D n) (u n)‖≤C₀)
    (hWeak : ∀ L : BulkGraph A.carrier→L[ℝ]ℝ,Tendsto
      (fun n=>L (ambientGraph (boundedThinRegion (D n)) A (boundedThinLift (D n) (u n)))) atTop (𝓝 (L v)))
    (hStrong : Tendsto (fun n=>ambientEmbed (boundedThinRegion (D n)) A
        (H1Mass (boundedThinRegion (D n)) (boundedThinLift (D n) (u n)))) atTop (𝓝 (ambientEmbed K A (H1Mass K w))))
    {g : ℝ→ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {a : ℝ} (ha : 0<a)
    (hs : ∀ x∉Ioo a (1-a),g x=0) :
    (∫ z,deriv g (euclideanX z)*partialMap K.carrier 0 w.val z ∂BulkMeasure K.carrier)+
      b*(∫ z,boundedLimitCoeff K g (euclideanX z)*H1Mass K w z ∂BulkMeasure K.carrier)=
      E₀*(∫ z,g (euclideanX z)*H1Mass K w z ∂BulkMeasure K.carrier) := by
  let J:=fun n=>boundedThinRegion (D n)
  let U (n : ℕ):=boundedThinLift (D n) (u n)
  obtain ⟨C,hC,hCb⟩:=continuous_compact_abs_bound hg.continuous hc
  have hSup : ∀ x∉Icc a (1-a),g x=0:=fun x hx=>hs x (fun h=>hx (Ioo_subset_Icc_self h))
  have hPart:=ambient_partial_limit_exact A J K hDA hKA (region_hausdorff_indicator A J K hHaus) U w v hW C₀ hC₀ hN hWeak 0
  have hG' := cont_memLp_bounded_region A.compactClosure subset_closure A.open_carrier.measurableSet
    ((hg.continuous_deriv (by simp)).comp euclideanX_lipschitz.continuous)
  have hGrad := ambient_weighted_weak_converges A J K hDA hKA
    (fun n=>partialMap (J n).carrier 0 (U n).val) (partialMap K.carrier 0 w.val) hPart.2 hG'
  have hG := cont_memLp_bounded_region A.compactClosure subset_closure A.open_carrier.measurableSet
    (hg.continuous.comp euclideanX_lipschitz.continuous)
  have hMass := ambient_weighted_weak_converges A J K hDA hKA
    (fun n=>H1Mass (J n) (U n)) (H1Mass K w) (fun L=>L.continuous.continuousAt.tendsto.comp hStrong) hG
  have hCoeff:=bounded_thin_coeff_ae_limit D K hHaus ha hSup
  have hBound : ∀ n,∀ᵐ z ∂BulkMeasure A.carrier,|boundedThinAxialCoeff (D n) g (euclideanX z)|≤2*C/a:=
    fun n=>ae_of_all _ fun z=>bounded_thin_axial_coeff_bound (D n) ha hC hCb hSup (euclideanX z)
  have hBound' : ∀ᵐ z ∂BulkMeasure A.carrier,|boundedLimitCoeff K g (euclideanX z)|≤2*C/a := by
    filter_upwards [planar_axial_ae_global A hCoeff] with z hz
    exact le_of_tendsto hz.abs (Eventually.of_forall fun n=>bounded_thin_axial_coeff_bound (D n) ha hC hCb hSup (euclideanX z))
  have hCLim:=ambient_weighted_strong_converges A J K hDA hKA
    (fun n=>H1Mass (J n) (U n)) (H1Mass K w) hStrong
    (fun n z=>boundedThinAxialCoeff (D n) g (euclideanX z)) (fun z=>boundedLimitCoeff K g (euclideanX z))
    (fun n=>((bounded_thin_axial_coeff_measurable (D n) hg.continuous.measurable).comp euclideanX_lipschitz.continuous.measurable).aestronglyMeasurable)
    (((bounded_limit_coeff_measurable K hg.continuous.measurable).comp euclideanX_lipschitz.continuous.measurable).aestronglyMeasurable)
    (2*C/a) (by positivity) hBound hBound' (planar_axial_ae_global A hCoeff)
  let R (n : ℕ) := (β n/Real.sqrt (alignedThickness (D n)))*(
    (∫ z,alignedEndpointDerivCoeff (D n) g z*partialMap (alignedRobinRegion (D n)).carrier 1 (u n).val z
      ∂BulkMeasure (alignedRobinRegion (D n)).carrier)+
    ∫ z,(1-|alignedNy (D n) z|)*g (euclideanX z)*H1Trace (alignedRobinCentered (D n)) (u n) z ∂alignedSurface (D n))
  have hβLim : Tendsto β atTop (𝓝 0) := by
    apply squeeze_zero hβ _ (by simpa using hThin.const_mul B)
    intro n
    exact (div_le_iff₀ (aligned_thickness_spec (D n)).2.1).mp (hRatio n)
  have hR : Tendsto R atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have H : Tendsto (fun n=>β n*C*Real.sqrt M+(alignedThickness (D n)/a)^2*
        Real.sqrt ((2*(1+1/a))*(∫ x in Ioo (0:ℝ) 1,g x^2))*Real.sqrt B*Real.sqrt M) atTop (𝓝 0) := by
      simpa using (((hβLim.mul_const C).mul_const (Real.sqrt M)).add
        (((((hThin.div_const a).pow 2).mul_const (Real.sqrt ((2*(1+1/a))*(∫ x in Ioo (0:ℝ) 1,g x^2)))).mul_const (Real.sqrt B)).mul_const (Real.sqrt M)))
    apply squeeze_zero (fun _=>norm_nonneg _) _ H
    intro n
    exact bounded_thin_residual_small (D n) (hβ n) (hu n) (hm n) (hE n) hB (hRatio n) hg.continuous ha hC hCb hs
  have hLeft := (hGrad.add (hRatioLim.mul hCLim)).add hR
  have hRight:=hELim.mul hMass
  have hEq (n : ℕ) := bounded_thin_axial_equation (D n) (hu n) (hg.of_le (by simp)) ha hC hCb hSup
  have H : Tendsto (fun n=>
      (∫ z,deriv g (euclideanX z)*partialMap (J n).carrier 0 (U n).val z ∂BulkMeasure (J n).carrier)+
      (β n/alignedThickness (D n))*(∫ z,boundedThinAxialCoeff (D n) g (euclideanX z)*H1Mass (J n) (U n) z ∂BulkMeasure (J n).carrier)+R n)
      atTop (𝓝 (E₀*(∫ z,g (euclideanX z)*H1Mass K w z ∂BulkMeasure K.carrier))) := by
    apply hRight.congr'
    exact Eventually.of_forall fun n=>(hEq n).symm
  simpa only [add_zero] using tendsto_nhds_unique hLeft H
#print axioms bounded_thin_limit_axial_equation
end RobinFull
