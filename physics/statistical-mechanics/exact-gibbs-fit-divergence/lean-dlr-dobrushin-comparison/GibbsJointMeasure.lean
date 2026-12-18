import GibbsInfiniteCoupling
open scoped BigOperators ENNReal
open Set Function Filter MeasureTheory
namespace GibbsFit.Binary
section Weighted
variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

noncomputable def weightedImage (μ : Measure X) (w : X→ℝ) (T : X→Y) : Measure Y :=
  (μ.withDensity (fun x=> (w x).toNNReal)).map T

theorem weightedImage_le (μ : Measure X) (w : X→ℝ) (T : X→Y) (hT : Measurable T)
    (hw : ∀ x,w x≤1) : weightedImage μ w T ≤ μ.map T := by
  refine Measure.map_mono ?_ hT
  have hle : (fun x=>((w x).toNNReal : ℝ≥0∞)) ≤ᵐ[μ] (fun _=>1) :=
    Eventually.of_forall (fun x=> ENNReal.coe_le_coe.mpr (by simpa using Real.toNNReal_mono (hw x)))
  exact (withDensity_mono hle).trans_eq withDensity_one

theorem weightedImage_integral (μ : Measure X) (w : X→ℝ) (T : X→Y) (hT : Continuous T)
    (hw : Continuous w) (hwp : ∀ x,0≤w x) (f : C(Y,ℝ)) :
    (∫ y,f y ∂weightedImage μ w T) = ∫ x,w x*f (T x) ∂μ := by
  unfold weightedImage
  rw [integral_map hT.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul hw.measurable.real_toNNReal]
  simp only [NNReal.smul_def,Real.coe_toNNReal _ (hwp _)]
  rfl
end Weighted

local notation "Cp" => CompactlySupportedContinuousMap SpinPair ℝ
noncomputable def couplingCoinWeight (a b : ℕ→ℝ) (j : ℤ) (u : Bool×Bool) (x : SpinPair) : ℝ :=
  jointCoin (generalPairKernel a j x.1) (generalPairKernel b j x.2) u.1 u.2

def updateSpinPair (j : ℤ) (u : Bool×Bool) (x : SpinPair) : SpinPair :=
  (update x.1 j u.1,update x.2 j u.2)

theorem updateSpinPair_cont (j : ℤ) (u : Bool×Bool) : Continuous (updateSpinPair j u) :=
  ((configuration_update_continuous j u.1).comp continuous_fst).prodMk
    ((configuration_update_continuous j u.2).comp continuous_snd)

theorem couplingCoinWeight_cont (a b : ℕ→ℝ) (ha : Summable (fun r=>|a r|))
    (hb : Summable (fun r=>|b r|)) (j : ℤ) (u : Bool×Bool) :
    Continuous (couplingCoinWeight a b j u) := by
  have hP := (generalPairKernel_continuous a ha j).comp
    (continuous_fst : Continuous (Prod.fst : SpinPair→Configuration))
  have hQ := (generalPairKernel_continuous b hb j).comp
    (continuous_snd : Continuous (Prod.snd : SpinPair→Configuration))
  obtain ⟨p,q⟩ := u
  cases p <;> cases q
  · exact continuous_const.sub (hP.max hQ)
  · exact (hQ.sub hP).max continuous_const
  · exact (hP.sub hQ).max continuous_const
  · exact hP.min hQ

theorem couplingCoinWeight_mem (a b : ℕ→ℝ) (j : ℤ) (u : Bool×Bool) (x : SpinPair) :
    couplingCoinWeight a b j u x ∈ Icc (0:ℝ) 1 := by
  have h (c : ℕ→ℝ) (y : Configuration) : generalPairKernel c j y ∈ Icc (0:ℝ) 1 :=
    ⟨(logistic_pos _).le,(logistic_lt_one _).le⟩
  refine ⟨jointCoin_nonneg (h a x.1) (h b x.2) _ _,?_⟩
  have hs := Finset.single_le_sum (f:=fun v : Bool =>
      jointCoin (generalPairKernel a j x.1) (generalPairKernel b j x.2) u.1 v)
    (fun v _=>jointCoin_nonneg (h a x.1) (h b x.2) _ v) (Finset.mem_univ u.2)
  rw [jointCoin_row] at hs
  exact hs.trans (by cases u.1; exact sub_le_self 1 (h a x.1).1; exact (h a x.1).2)

noncomputable def jointInfiniteHeatBath (a b : ℕ→ℝ) (j : ℤ) (γ : Measure SpinPair) :
    Measure SpinPair :=
  ∑ u : Bool×Bool, weightedImage γ (couplingCoinWeight a b j u) (updateSpinPair j u)

theorem jointInfiniteHeatBath_integral (a b : ℕ→ℝ) (ha : Summable (fun r=>|a r|))
    (hb : Summable (fun r=>|b r|)) (j : ℤ) (γ : Measure SpinPair) [IsProbabilityMeasure γ] (f : Cp) :
    (∫ x,f x ∂jointInfiniteHeatBath a b j γ) =
      ∫ x,(∑ u, couplingCoinWeight a b j u x*f (updateSpinPair j u x)) ∂γ := by
  unfold jointInfiniteHeatBath
  have hFin (u : Bool×Bool) : IsFiniteMeasure
      (weightedImage γ (couplingCoinWeight a b j u) (updateSpinPair j u)) :=
    isFiniteMeasure_of_le _ (weightedImage_le γ _ _ (updateSpinPair_cont j u).measurable
      (fun x=>(couplingCoinWeight_mem a b j u x).2))
  have hInt (u : Bool×Bool) : Integrable (⇑f)
      (weightedImage γ (couplingCoinWeight a b j u) (updateSpinPair j u)) := by
    letI := hFin u
    exact f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  rw [integral_finset_sum_measure (fun u _=> hInt u)]
  have he (u : Bool×Bool) :
      (∫ x,f x ∂weightedImage γ (couplingCoinWeight a b j u) (updateSpinPair j u)) =
        ∫ x,couplingCoinWeight a b j u x*f (updateSpinPair j u x) ∂γ :=
    weightedImage_integral γ _ _ (updateSpinPair_cont j u) (couplingCoinWeight_cont a b ha hb j u)
      (fun x=>(couplingCoinWeight_mem a b j u x).1) f.toContinuousMap
  simp_rw [he]
  rw [integral_finset_sum]
  intro u _
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  exact (couplingCoinWeight_cont a b ha hb j u).mul (f.continuous.comp (updateSpinPair_cont j u))

theorem jointCoin_total (p q : ℝ) : (∑ u : Bool×Bool, jointCoin p q u.1 u.2)=1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [jointCoin_row]
  rw [Fintype.sum_bool]
  simp [wordCoin]
end GibbsFit.Binary

