import OseenActualCartesianLipschitz
open Set Filter Real MeasureTheory
noncomputable section
namespace OseenRecovery

theorem regularChart_measurable (T γ l0 l r r0:ℝ) : MeasurableSet (regularChart T γ l0 l r r0) := by
  unfold regularChart
  have h (i:Fin 3) (a:ℝ):MeasurableSet {x:Vec3|x i≠a}:=(measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl
  exact chartDomain_measurable.inter ((h 0 32).inter ((h 0 T).inter ((h 0 (T+γ)).inter ((h 1 l0).inter ((h 1 l).inter ((h 1 r).inter (h 1 r0)))))))

theorem aeRegularCartesian (T γ l0 l r r0:ℝ) :
    ∀ᵐ y ∂volume.restrict euclideanUnitBall,y∈chartMap '' regularChart T γ l0 l r r0 := by
  rw [←Measure.restrict_congr_set chartImage_ae_ball]
  have hnull := ae_iff.mp (aeRegularChart T γ l0 l r r0)
  change (volume.restrict chartDomain) (regularChart T γ l0 l r r0)ᶜ=0 at hnull
  rw [Measure.restrict_apply ((regularChart_measurable T γ l0 l r r0).compl)] at hnull
  have hbad : volume (chartDomain \ regularChart T γ l0 l r r0)=0 := by
    rwa [show chartDomain \ regularChart T γ l0 l r r0 = (regularChart T γ l0 l r r0)ᶜ ∩ chartDomain by ext x; simp; tauto]
  have himage := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (volume:Measure Vec3) (chart_contDiff.differentiable le_rfl).differentiableOn hbad
  have hgood : ∀ᵐ y ∂volume.restrict (chartMap '' chartDomain), y∈chartMap '' chartDomain :=
    ae_restrict_mem (measurable_image_of_fderivWithin chartDomain_measurable (fun x _=>(chart_hasFDerivAt x).hasFDerivWithinAt) chartMap_injOn)
  have hnot : ∀ᵐ y ∂volume.restrict (chartMap '' chartDomain),y∉chartMap '' (chartDomain \ regularChart T γ l0 l r r0) := by
    apply ae_iff.mpr
    simpa only [not_not] using (measure_mono_null (F:=Measure Vec3) (μ:=volume.restrict (chartMap '' chartDomain)) (s:=chartMap '' (chartDomain \ regularChart T γ l0 l r r0)) (t:=chartMap '' (chartDomain \ regularChart T γ l0 l r r0)) (Subset.rfl)
      (le_antisymm ((Measure.restrict_le_self) _ |>.trans_eq himage) bot_le))
  filter_upwards [hgood,hnot] with y hy hn
  obtain ⟨x,hx,rfl⟩:=hy
  exact ⟨x,by by_contra hh; exact hn ⟨x,⟨hx,hh⟩,rfl⟩,rfl⟩

theorem actualFieldDifferentiableAE (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N) :
    ∀ᵐ y ∂volume.restrict euclideanUnitBall,DifferentiableAt ℝ (cartField T γ l0 l r r0 N) y := by
  filter_upwards [aeRegularCartesian T γ l0 l r r0] with y hy
  obtain ⟨x,hx,rfl⟩:=hy
  exact cartField_differentiableAt_chart T γ l0 l r r0 N x hT hγ h1 h2 h3 hN hx

theorem actualFieldUnitAE (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N) :
    ∀ᵐ y ∂volume.restrict euclideanUnitBall,vdot (cartField T γ l0 l r r0 N y) (cartField T γ l0 l r r0 N y)=1 := by
  filter_upwards [aeRegularCartesian T γ l0 l r r0] with y hy
  obtain ⟨x,hx,rfl⟩:=hy
  rw [cartFieldChart T γ l0 l r r0 N x hx.1]
  exact physicalField_unit T γ l0 l r r0 N _ _ _ hT hγ h1 h2 h3 hN

theorem ballFinite : volume euclideanUnitBall≠⊤ := by
  have hs : euclideanUnitBall ⊆ Icc (fun _:Fin 3=>(-1:ℝ)) (fun _:Fin 3=>(1:ℝ)) := by
    intro y hy
    change vdot y y<1 at hy
    unfold vdot at hy
    constructor <;> intro i <;> fin_cases i <;> simp only [Fin.reduceFinMk] <;> nlinarith only [hy,sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2)]
  exact ne_of_lt (measure_lt_top_of_subset hs isCompact_Icc.measure_lt_top.ne)

theorem actualFieldSquareIntegrable (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N) :
    IntegrableOn (fun y=>vdot (cartField T γ l0 l r r0 N y) (cartField T γ l0 l r r0 N y)) euclideanUnitBall volume := by
  apply (integrableOn_const (C:=(1:ℝ)) ballFinite).congr
  filter_upwards [actualFieldUnitAE T γ l0 l r r0 N hT hγ h1 h2 h3 hN] with y hy
  exact hy.symm

#print axioms actualFieldDifferentiableAE
#print axioms actualFieldSquareIntegrable
end OseenRecovery
