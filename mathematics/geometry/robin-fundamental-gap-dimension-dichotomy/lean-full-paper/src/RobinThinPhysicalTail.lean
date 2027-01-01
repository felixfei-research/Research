import RobinThinAgmonSmoothLimit
import RobinThinGap
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open RobinThin
set_option maxHeartbeats 1000000
theorem thin_physical_tail (k : ℕ) {D β C C₀ ε b E : ℝ}
    (hD : 0<D) (hβ : 0<β) (hC : 0≤C) (hε : 0<ε) (hε1 : ε≤1)
    (hb : β/2≤b) (hb' : b≤2*β) (hCC : C₀*b^2≤C)
    (hUpper : E≤(b/ε)*RobinGap.ratio (k+2) (3/40)+C)
    (hSmall : 8*C*ε≤β*pressureGap k)
    (hTrans : ∀ u : H1 (thinPhysicalRegion k D ε hD hε),
      (∫ z,thinPressurePotential k D ε b C₀ (z 0)*(H1Mass _ u z)^2 ∂BulkMeasure (thinPhysicalRegion k D ε hD hε).carrier)≤
        (∑ i : Fin (k+2),‖partialMap (thinPhysicalRegion k D ε hD hε).carrier i.succ u.val‖^2)+
        b*‖H1Trace (thinPhysicalCentered k D ε hD hε) u‖^2)
    (u : H1 (thinPhysicalRegion k D ε hD hε)) (hu : WeakRobinEigen (thinPhysicalCentered k D ε hD hε) b E u)
    (hnorm : ‖H1Mass _ u‖=1) :
    (∫ z in {z : Point (k+3) | |z 0|≤D/8},(H1Mass _ u z)^2 ∂BulkMeasure (thinPhysicalRegion k D ε hD hε).carrier)≤
      tailBound k D β C ε := by
  let K:=thinPhysicalCentered k D ε hD hε
  let μ:=BulkMeasure K.region.carrier
  let ψ:=H1Mass K.region u
  let κ:=wallRate k β
  let c:=barrierDepth k β
  let B:=exteriorDrop k β C
  let V:=fun z : Point (k+3)=>thinPressurePotential k D ε b C₀ (z 0)-E
  have hb0 : 0≤b:= (by positivity : 0≤β/2).trans hb
  have hc : 0<c := by dsimp [c,barrierDepth]; exact mul_pos hβ (pressureGap_pos k) |> fun h=>div_pos h (by norm_num)
  have hκ : 0<κ := by dsimp [κ,wallRate]; exact div_pos (Real.sqrt_pos.2 hc) (by norm_num)
  have hκc : κ^2≤c/2 := by
    change (Real.sqrt c/2)^2≤c/2
    rw [div_pow,Real.sq_sqrt hc.le]
    linarith
  have hB : 0≤B := by
    have hP : RobinGap.ratio (k+2) (1/10)≤RobinGap.ratio (k+2) (3/40) :=
      (RobinGap.ratio_strictAntiOn _).antitoneOn (by constructor <;> norm_num)
        (by constructor <;> norm_num) (by norm_num)
    dsimp [B,exteriorDrop]
    exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hP)) (by positivity)
  let A:=thinWallApprox k D κ ε hD hκ.le hε
  have hEn:=thin_weighted_agmon_limit k hD hε hb0 hTrans u hu A
  have hbar : ∀ᵐ z ∂μ,|z 0|<D/4→c/ε≤V z := by
    filter_upwards with z hz
    have H:=raw_transverse_barrier (d:=k+2) hD hβ hb hε hC hUpper hSmall hz.le
    have hP:=thin_pressure_potential_inside k hD (by linarith : |z 0|<D/2) (ε:=ε) (β:=b) (C:=C₀)
    dsimp [V,c,barrierDepth,pressureGap]
    rw [hP]
    unfold transversePotential at H
    rw [div_div] 
    linarith
  have hfloor : ∀ᵐ z ∂μ,-B/ε≤V z := by
    filter_upwards [ae_restrict_mem K.region.open_carrier.measurableSet] with z hz
    have hx : |z 0|<D/2 := (show thinCoordinates k z∈thinCutCube k D ε from hz).1
    have H:=raw_transverse_floor (d:=k+2) hD hβ hb hb' hε hε1 hC hUpper hx.le
    have hP:=thin_pressure_potential_inside k hD hx (ε:=ε) (β:=b) (C:=C₀)
    dsimp [V,B,exteriorDrop]
    rw [hP]
    unfold transversePotential at H
    linarith
  have hm : ∫ z,ψ z^2 ∂μ=1 := by
    rw [←EndoConnected.endo_Lp_norm_sq]
    change ‖H1Mass K.region u‖^2=1
    have H : ‖H1Mass K.region u‖=1:=hnorm
    rw [H,one_pow]
  have hψ := (Lp.memLp ψ).integrable_sq
  have hI1 : Integrable (fun z=>(wall D κ ε (z 0)*ψ z)^2) μ := by
    have H:=weighted_square_integrable μ ψ (a:=fun z=>wall D κ ε (z 0)) (V:=fun _=>1)
      (A.measurable.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous.measurable).aestronglyMeasurable
      aestronglyMeasurable_const A.nonneg zero_le_one (ae_of_all _ fun z=>A.boundLim (z 0)) (ae_of_all _ fun z=>by norm_num)
    simpa using H
  have hI2 : Integrable (fun z=>(wallSlope D κ ε (z 0)*ψ z)^2) μ := by
    have H:=weighted_square_integrable μ ψ (a:=fun z=>wallSlope D κ ε (z 0)) (V:=fun _=>1)
      (A.derivMeasurable.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous.measurable).aestronglyMeasurable
      aestronglyMeasurable_const A.nonneg zero_le_one A.derivBoundLim (ae_of_all _ fun z=>by norm_num)
    simpa using H
  have hV : Continuous V:=((thin_pressure_potential_continuous k hD ε b C₀).comp
    (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous).sub continuous_const
  obtain ⟨M,hM⟩:=(K.region.compactClosure.image hV).isBounded.exists_norm_le
  have hVB : ∀ᵐ z ∂μ,|V z|≤max M 0 := by
    filter_upwards [ae_restrict_mem K.region.open_carrier.measurableSet] with z hz
    exact (hM _ (mem_image_of_mem _ (subset_closure hz))).trans (le_max_left _ _)
  have hI3 := weighted_square_integrable μ ψ
    (A.measurable.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous.measurable).aestronglyMeasurable
    hV.aestronglyMeasurable A.nonneg (le_max_right _ _) (ae_of_all _ fun z=>A.boundLim (z 0)) hVB
  exact actual_agmon_barrier_mass μ hD hκ hε hc hB hκc
    (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous.measurable hψ hm hI1 hI2 hI3 hbar hfloor hEn
#print axioms thin_physical_tail
end RobinFull
