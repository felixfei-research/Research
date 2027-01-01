import RobinThinSmoothWeightReadout
import RobinThinWeightApproxData
import RobinWeightedSquareConvergence
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1000000
theorem thin_weighted_agmon_limit (k : ℕ) {D ε β E C : ℝ} (hD : 0<D) (hε : 0<ε)
    (hβ : 0≤β)
    (hTrans : ∀ u : H1 (thinPhysicalRegion k D ε hD hε),
      (∫ z,thinPressurePotential k D ε β C (z 0)*(H1Mass _ u z)^2 ∂BulkMeasure (thinPhysicalRegion k D ε hD hε).carrier)≤
        (∑ i : Fin (k+2),‖partialMap (thinPhysicalRegion k D ε hD hε).carrier i.succ u.val‖^2)+
        β*‖H1Trace (thinPhysicalCentered k D ε hD hε) u‖^2)
    (u : H1 (thinPhysicalRegion k D ε hD hε)) (hu : WeakRobinEigen (thinPhysicalCentered k D ε hD hε) β E u)
    {w w' : ℝ→ℝ} (A : ThinWeightApprox k D ε hD hε w w') :
    (∫ z,(thinPressurePotential k D ε β C (z 0)-E)*(w (z 0)*H1Mass _ u z)^2
      ∂BulkMeasure (thinPhysicalRegion k D ε hD hε).carrier)≤
      ∫ z,(w' (z 0)*H1Mass _ u z)^2 ∂BulkMeasure (thinPhysicalRegion k D ε hD hε).carrier := by
  let K:=thinPhysicalCentered k D ε hD hε
  let μ:=BulkMeasure K.region.carrier
  let ψ:=H1Mass K.region u
  let P:=fun z : Point (k+3)=>thinPressurePotential k D ε β C (z 0)
  let V:=fun z : Point (k+3)=>P z-E
  have hP : Continuous P := (thin_pressure_potential_continuous k hD ε β C).comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous
  have hV : Continuous V:=hP.sub continuous_const
  obtain ⟨M,hM⟩:=(K.region.compactClosure.image hV).isBounded.exists_norm_le
  have hVB : ∀ᵐ z ∂μ,|V z|≤max M 0 := by
    filter_upwards [ae_restrict_mem K.region.open_carrier.measurableSet] with z hz
    exact (hM _ (mem_image_of_mem _ (subset_closure hz))).trans (le_max_left _ _)
  have hL := weighted_square_tendsto μ ψ (fun n z=>A.f n (z 0)) (fun z=>w (z 0)) V
    (fun n=>((A.diff n).continuous.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous).aestronglyMeasurable)
    (A.measurable.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous.measurable).aestronglyMeasurable
    hV.aestronglyMeasurable A.nonneg (le_max_right _ _)
    (fun n=>ae_of_all _ fun z=>A.bound n (z 0)) (ae_of_all _ fun z=>A.boundLim (z 0)) hVB
    (ae_of_all _ fun z=>A.valueLimit (z 0))
  have hR := weighted_square_tendsto μ ψ (fun n z=>deriv (A.f n) (z 0)) (fun z=>w' (z 0)) (fun _=>1)
    (fun n=>(((A.diff n).continuous_deriv (by norm_num)).comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous).aestronglyMeasurable)
    (A.derivMeasurable.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous.measurable).aestronglyMeasurable
    aestronglyMeasurable_const A.nonneg zero_le_one
    (fun n=>ae_of_all _ fun z=>A.derivBound n (z 0)) A.derivBoundLim (ae_of_all _ fun z=>by norm_num) A.derivLimit
  change (∫ z,V z*(w (z 0)*ψ z)^2 ∂μ)≤∫ z,(w' (z 0)*ψ z)^2 ∂μ
  simp only [one_mul] at hR
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards with n
  let m:=axialMultiplier (0:Fin (k+3)) (A.f n) (A.diff n) A.C A.nonneg (A.bound n) (A.derivBound n)
  let v:=mulH1 K.region m u
  have H:=thin_axial_weight_identity k K u hu (A.f n) (A.diff n) A.C A.nonneg (A.bound n) (A.derivBound n)
  change robinActualQ K β v-E*‖H1Mass K.region v‖^2=∫ z,(deriv (A.f n) (z 0)*ψ z)^2 ∂μ at H
  have hmass : ‖H1Mass K.region v‖^2=∫ z,(A.f n (z 0)*ψ z)^2 ∂μ :=
    thin_axial_weight_mass_sq k K.region u (A.f n) (A.diff n) A.C A.nonneg (A.bound n) (A.derivBound n)
  have HT:=hTrans v
  change (∫ z,P z*(H1Mass K.region v z)^2 ∂μ)≤
    (∑ i : Fin (k+2),‖partialMap K.region.carrier i.succ v.val‖^2)+β*‖H1Trace K v‖^2 at HT
  have HQ : (∫ z,P z*(H1Mass K.region v z)^2 ∂μ)≤robinActualQ K β v := by
    unfold robinActualQ
    rw [Fin.sum_univ_succ]
    linarith [sq_nonneg ‖partialMap K.region.carrier 0 v.val‖]
  have he : (∫ z,P z*(H1Mass K.region v z)^2 ∂μ)=∫ z,P z*(A.f n (z 0)*ψ z)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [smooth_mul_mass_ae K.region m u] with z hz
    change H1Mass K.region v z=A.f n (z 0)*ψ z at hz
    rw [hz]
  rw [he] at HQ
  have hI1 : Integrable (fun z=>(A.f n (z 0)*ψ z)^2) μ := by
    have HI:=weighted_square_integrable μ ψ (a:=fun z=>A.f n (z 0)) (V:=fun _=>1)
      ((A.diff n).continuous.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous |>.aestronglyMeasurable)
      aestronglyMeasurable_const A.nonneg zero_le_one (ae_of_all _ fun z=>A.bound n (z 0)) (ae_of_all _ fun z=>by norm_num)
    simpa using HI
  have hI2 : Integrable (fun z=>P z*(A.f n (z 0)*ψ z)^2) μ := by
    have hpB : ∀ᵐ z ∂μ,|P z|≤max M 0+|E| := by
      filter_upwards [hVB] with z hz
      change |P z-E|≤max M 0 at hz
      have H0 := abs_sub_le (P z) E 0
      rw [sub_zero,sub_zero] at H0
      exact H0.trans (add_le_add_right hz |E|)
    exact weighted_square_integrable μ ψ ((A.diff n).continuous.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous |>.aestronglyMeasurable)
      hP.aestronglyMeasurable A.nonneg (by positivity) (ae_of_all _ fun z=>A.bound n (z 0)) hpB
  change (∫ z,(P z-E)*(A.f n (z 0)*ψ z)^2 ∂μ)≤_
  simp_rw [sub_mul]
  rw [integral_sub hI2 (hI1.const_mul E),integral_const_mul,←hmass,←H]
  linarith
#print axioms thin_weighted_agmon_limit
end RobinFull
