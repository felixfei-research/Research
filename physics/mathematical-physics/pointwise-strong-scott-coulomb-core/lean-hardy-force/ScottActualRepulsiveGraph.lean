import ScottActualCoulombPotential

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {ι : Type*} [Fintype ι]

def finiteSmoothedRepulsion (s τ : ℝ) (c : ι → Space) (x : Space) : ℝ :=
  ∑ j, smoothedCoulomb s τ (c j) x

theorem coulombR_ge_tau {τ : ℝ} (hτ : 0<τ) (c x : Space) : τ ≤ coulombR τ c x := by
  unfold coulombR
  calc
    τ = Real.sqrt (τ^2) := (Real.sqrt_sq hτ.le).symm
    _ ≤ Real.sqrt (τ^2+‖x-c‖^2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem finiteSmoothedRepulsion_bound {s τ : ℝ} (hs : 0≤s) (hτ : 0<τ) (c : ι → Space) (x : Space) :
    0 ≤ finiteSmoothedRepulsion s τ c x ∧
      finiteSmoothedRepulsion s τ c x ≤ Fintype.card ι * (s/τ) := by
  unfold finiteSmoothedRepulsion smoothedCoulomb
  constructor
  · exact Finset.sum_nonneg (fun j _ => div_nonneg hs (coulombR_pos hτ _ _).le)
  · calc
      _ ≤ ∑ _j : ι, s/τ :=
        Finset.sum_le_sum (fun j _ => div_le_div_of_nonneg_left hs hτ (coulombR_ge_tau hτ _ _))
      _ = _ := by simp

theorem smooth_finite_repulsive_pair_nonneg (G : Space → V)
    (hG : ContDiff ℝ 2 G) (hS : HasCompactSupport G)
    {s τ : ℝ} (hs : 0≤s) (hτ : 0<τ) (c : ι → Space) :
    0≤∫ x : Space, ⟪finiteSmoothedRepulsion s τ c x • G x, realNegLap G x⟫_ℝ := by
  have hI (j : ι) : Integrable (fun x : Space => ⟪smoothedCoulomb s τ (c j) x • G x, realNegLap G x⟫_ℝ) := by
    apply (((smoothedCoulomb_contDiff hτ s (c j)).continuous.smul hG.continuous).inner
      (realNegLap_continuous G hG)).integrable_of_hasCompactSupport
    exact hS.mono' (fun x hx => by apply subset_tsupport; intro hz; exact hx (by simp [hz]))
  unfold finiteSmoothedRepulsion
  simp_rw [Finset.sum_smul, sum_inner]
  rw [integral_finset_sum _ (fun j _ => hI j)]
  exact Finset.sum_nonneg (fun j _ => smooth_superharmonic_pairing_nonneg G (smoothedCoulomb s τ (c j))
    hG hS (smoothedCoulomb_contDiff hτ s _) (fun x => div_nonneg hs (coulombR_pos hτ _ _).le)
    (actual_smoothedCoulomb_superharmonic hs hτ _))

variable {Ω : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [SFinite μ]

def productSmoothedRepulsion (s τ : ℝ) (c : Ω → ι → Space) (z : Ω × Space) : ℝ :=
  finiteSmoothedRepulsion s τ (c z.1) z.2

theorem productSmoothedRepulsion_measurable (s τ : ℝ) (c : Ω → ι → Space)
    (hc : ∀ j, Measurable (fun y => c y j)) :
    Measurable (productSmoothedRepulsion s τ c) := by
  unfold productSmoothedRepulsion finiteSmoothedRepulsion smoothedCoulomb coulombR
  apply Finset.measurable_sum _ _
  intro j hj
  have hm : Measurable (fun z : Ω × Space => c z.1 j) := (hc j).comp measurable_fst
  fun_prop

theorem actual_l2_real_pair_integrable {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {F T : α → V} (hF : MemLp F 2 ν) (hT : MemLp T 2 ν) :
    Integrable (fun z => ⟪F z,T z⟫_ℝ) ν := by
  have h : MemLp (fun z => ‖F z‖*‖T z‖) 1 ν := hT.norm.mul' hF.norm
  exact (memLp_one_iff_integrable.mp h).mono' (hF.1.inner hT.1)
    (ae_of_all _ (fun z => norm_inner_le_norm _ _))

theorem bounded_real_weight_memLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (w : α → ℝ) (hw : AEStronglyMeasurable w ν) {C : ℝ} (hC : 0≤C)
    (hb : ∀ᵐ z ∂ν, |w z|≤C) (F : α→V) (hF : MemLp F 2 ν) :
    MemLp (fun z => w z • F z) 2 ν := by
  apply (hF.norm.const_mul C).mono' (hw.smul hF.1)
  filter_upwards [hb] with z hz
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

theorem product_smooth_finite_repulsive_pair_nonneg (G : Ω→Space→V)
    (hG : ∀ᵐ y ∂μ, ContDiff ℝ 2 (G y) ∧ HasCompactSupport (G y))
    {s τ : ℝ} (hs : 0≤s) (hτ : 0<τ) (c : Ω→ι→Space)
    (hc : ∀ j, Measurable (fun y => c y j))
    (hGL : MemLp (fun z : Ω×Space => G z.1 z.2) 2 (μ.prod volume))
    (hTL : MemLp (fun z : Ω×Space => realNegLap (G z.1) z.2) 2 (μ.prod volume)) :
    0≤∫ z : Ω×Space, ⟪productSmoothedRepulsion s τ c z • G z.1 z.2, realNegLap (G z.1) z.2⟫_ℝ ∂μ.prod volume := by
  have hw : AEStronglyMeasurable (productSmoothedRepulsion s τ c) (μ.prod volume) := (productSmoothedRepulsion_measurable s τ c hc).aestronglyMeasurable
  have hC : 0≤(Fintype.card ι : ℝ)*(s/τ) := by positivity
  have hb : ∀ᵐ z : Ω×Space ∂(μ.prod volume), |productSmoothedRepulsion s τ c z| ≤
      (Fintype.card ι : ℝ)*(s/τ) := ae_of_all _ (fun z => by
        obtain ⟨h0,h1⟩ := finiteSmoothedRepulsion_bound hs hτ (c z.1) z.2
        unfold productSmoothedRepulsion
        rwa [abs_of_nonneg h0])
  have hW := bounded_real_weight_memLp _ hw hC hb _ hGL
  rw [integral_prod _ (actual_l2_real_pair_integrable hW hTL)]
  apply integral_nonneg_of_ae
  filter_upwards [hG] with y hy
  exact smooth_finite_repulsive_pair_nonneg (G y) hy.1 hy.2 hs hτ (c y)

end
end ScottFourier
#print axioms ScottFourier.smooth_finite_repulsive_pair_nonneg
#print axioms ScottFourier.product_smooth_finite_repulsive_pair_nonneg
