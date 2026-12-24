import CriticalRange.HLYRawToSamePathJoin
import CriticalRange.HLYLiteralAEClosedDyadicModulus
import CriticalRange.HLYOriginalFullClosedDyadicStage
import CriticalRange.HLYDeterministicGaugeCosts
import Lean.Elab.Tactic.Omega
import Mathlib.MeasureTheory.Constructions.Pi

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace CriticalRange
namespace HLYOriginalCoverSynthesis
noncomputable section

open HLYDeterministicGaugeCosts
open HLYClosedWindowCharge (E coordinateClosedBox circumscribedRadius windowGood)
open HLYClosedDyadicStage (unitDyadicCellIndex unitDyadicClosedCell
  original_two_window_residual_closed_cover)

private theorem stage_coordinate_box_volume (N : ℕ) (u v : ℝ) :
    (volume : Measure (E N)) (coordinateClosedBox N u v) =
      (ENNReal.ofReal (v-u))^N := by
  let B : Set (Fin N → ℝ) := univ.pi (fun _ => Icc u v)
  let f : E N → (Fin N → ℝ) := WithLp.ofLp
  have hB : MeasurableSet B := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hf : MeasurePreserving f volume volume := PiLp.volume_preserving_ofLp (Fin N)
  have hEq : coordinateClosedBox N u v = f ⁻¹' B := by
    ext t
    change (∀ c : Fin N, t c ∈ Icc u v) ↔ ∀ c ∈ (univ : Set (Fin N)), t c ∈ Icc u v
    simp only [Set.mem_univ, true_implies]
  calc
    _ = (Measure.map f volume) B := by rw [hEq, Measure.map_apply hf.measurable hB]
    _ = (volume : Measure (Fin N → ℝ)) B := by rw [hf.map_eq]
    _ = _ := by unfold B; simp only [volume_pi_pi, Real.volume_Icc,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem stage_box_restrict_finite (N : ℕ) (u v : ℝ) :
    IsFiniteMeasure ((volume : Measure (E N)).restrict (coordinateClosedBox N u v)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, stage_coordinate_box_volume]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

private theorem stage_index_range {M : ℕ} (hM : 2 ≤ M) :
    let ic := HLYFrequencyLaw.hlyCoarseIndex M
    let jf := HLYFrequencyLaw.hlyFineIndex M
    (∀ b, M ≤ ic b ∧ ic b ≤ 2*M^5) ∧ (∀ c, M ≤ jf c ∧ jf c ≤ 2*M^5) ∧
      (∀ c b, ic b ≤ jf c) ∧ M ≤ 2*M^5 := by
  intro ic jf
  have hM₁ : 1 ≤ M := le_trans (by decide : 1 ≤ (2:ℕ)) hM
  have hM₃ : M ≤ M^3 := by
    simpa using pow_le_pow_right₀ hM₁ (by decide : (1:ℕ) ≤ 3)
  have hM₂ : M ≤ M^2 := by
    simpa using pow_le_pow_right₀ hM₁ (by decide : (1:ℕ) ≤ 2)
  have hMS : M+M^3 ≤ M^5 := calc
    _ ≤ 2*M^3 := by omega
    _ ≤ M^2*M^3 := Nat.mul_le_mul_right _ (hM.trans hM₂)
    _ = M^5 := by rw [← pow_add]
  have hL : M ≤ 2*M^5 := by omega
  refine ⟨?_, ?_, ?_, hL⟩
  · intro b
    have hb := b.isLt
    change M ≤ M+b.val ∧ M+b.val ≤ 2*M^5
    omega
  · intro c
    have hc := c.isLt
    change M ≤ M+M^3+c.val ∧ M+M^3+c.val ≤ 2*M^5
    omega
  · intro c b
    have hb := b.isLt
    change M+b.val ≤ M+M^3+c.val
    omega

/-- Every sufficiently late stage covers the entire original unit-cube
image on one probability-one event. The countable closed balls have a
vanishing diameter cap and one deterministic finite gauge budget.
The same-path bad anchor estimates now follow from the original finite law. -/
theorem original_hly_eventual_finite_budget_closed_ball_covers_from_original_law
    {N d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (hN : 0 < N) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × PittSpectralSpace N → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    {H : ℝ} (hH : 0 < H) (hH₁ : H < 1)
    (hDim : H*(d:ℝ)=(N:ℝ)) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t))) :
    ∃ (budget : ℝ≥0∞) (cap : ℕ → ℝ≥0∞), budget ≠ ∞ ∧
      Tendsto cap atTop (𝓝 0) ∧
      ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
        ∃ (L : Type) (_ : Countable L) (z : L → E d) (r : L → ℝ),
          ((fun t => x (ω,t)) '' coordinateClosedBox N 0 1 ⊆ ⋃ l, closedBall (z l) (r l)) ∧
          (∀ l, 0 ≤ r l) ∧ (∀ l, ENNReal.ofReal (2*r l) ≤ cap k) ∧
          (∑' l, criticalDiameterGauge d (ENNReal.ofReal (2*r l))) ≤ budget := by
  classical
  have hd : 0 < d := by
    by_contra h
    have hdz : d = 0 := Nat.eq_zero_of_not_pos h
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [hdz, Nat.cast_zero, mul_zero] at hDim
    exact (ne_of_gt hNpos) hDim.symm
  obtain ⟨a, _u, ζ, β, J, ha, _hu, _hu₂, hζ, hβ₁, hβ, hJ, hMk, hBad⟩ :=
    HLYRawToSamePathJoin.hly_actual_two_window_bad_anchor_volumes_from_original_law
      hN hd P x hx hH hH₁ hDim law
  obtain ⟨C,hC,hMod⟩ := HLYDyadicPath.original_fbm_ae_uniform_closed_dyadic_cell_modulus
    P x hx hcx hH law
  let χ : ℝ := 3*((d:ℝ)+1)
  have hχ : 1 ≤ χ := by dsimp only [χ]; linarith only [show 0 ≤ (d:ℝ) by positivity]
  obtain ⟨Cc,Cf,A,hCc,hCf,hA,hPrices⟩ :=
    hly_three_geometric_gauge_budgets d hH ha hζ hβ hχ hC hJ
  let M := hlyOuterScale J
  let L := fun k => hlyLastScaleLog ζ (M k)
  let cap := fun k => ENNReal.ofReal (12*χ*hlyOriginalScaleRadius ζ (M k))
  let μ : Measure (E N) := volume
  let I := coordinateClosedBox N 0 1
  let V := coordinateClosedBox N (-1) 2
  let W := coordinateClosedBox N (-2) 3
  let ν_c := μ.restrict V
  let ν_f := μ.restrict I
  letI : IsFiniteMeasure ν_c := stage_box_restrict_finite N (-1) 2
  letI : IsFiniteMeasure ν_f := stage_box_restrict_finite N 0 1
  let B := ENNReal.ofReal Cc*μ W + ENNReal.ofReal Cf*μ V + ENNReal.ofReal A*μ I
  have hB : B ≠ ∞ := by
    dsimp only [B,μ,W,V,I]
    rw [stage_coordinate_box_volume, stage_coordinate_box_volume, stage_coordinate_box_volume]
    apply ENNReal.add_ne_top.mpr
    refine ⟨ENNReal.add_ne_top.mpr ⟨?_,?_⟩,?_⟩ <;>
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hCap : Tendsto cap atTop (𝓝 0) := by
    have hR := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hlyOuterFirstScaleLog_tendsto hζ hMk)
    have hC0 : Tendsto (fun k => 12*χ*hlyOriginalScaleRadius ζ (M k)) atTop (𝓝 0) := by
      simpa only [M,mul_zero] using
        (tendsto_const_nhds (x := 12*χ)).mul hR
    simpa only [cap, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hC0
  have hLast : Tendsto L atTop atTop := by
    have hIx : Tendsto (fun k : ℕ => 2*(M k)^5) atTop atTop := by
      apply tendsto_atTop_mono _ tendsto_id
      intro k
      have hMp : M k ≤ (M k)^5 := by
        simpa using pow_le_pow_right₀ (show 1 ≤ hlyOuterScale J k from Nat.one_le_two_pow)
          (by decide : (1:ℕ) ≤ 5)
      have hTwo : (M k)^5 ≤ 2*(M k)^5 := by omega
      exact (hMk k).trans (hMp.trans hTwo)
    exact (tendsto_pow_atTop_atTop_of_one_lt hζ).comp hIx
  have hLevel := (residualDyadicLevel_tendsto hH).comp hLast
  have hVolume := hBad ν_c ν_f
  refine ⟨B,cap,hB,hCap,?_⟩
  filter_upwards [hVolume,hMod] with ω hωVolume hωMod
  have hωStageMod := hLevel.eventually hωMod
  filter_upwards [hωVolume,hωStageMod,hPrices,eventually_ge_atTop (2:ℕ)] with
    k hVk hModk hPk hk
  let D := M k
  let j := residualDyadicLevel H (L k)
  let ρ := residualDyadicRadius H C j
  let f := fun t : E N => x (ω,t)
  let g := fun r : ℝ => criticalDiameterGauge d (ENNReal.ofReal (2*r))
  let ic := HLYFrequencyLaw.hlyCoarseIndex D
  let jf := HLYFrequencyLaw.hlyFineIndex D
  let rc := fun b => hlyOriginalScaleRadius ζ (ic b)
  let rf := fun c => hlyOriginalScaleRadius ζ (jf c)
  let Rc := fun b => (rc b)^β
  let Rf := fun c => (rf c)^β
  let mc := fun b => hlyOriginalWindowThreshold d H a ζ β (ic b) k
  let mf := fun c => hlyOriginalWindowThreshold d H a ζ β (jf c) 0
  let S := hlyOriginalScaleRadius ζ D
  let Gc := windowGood f V Rc rc mc
  let Gf := windowGood f I Rf rf mf
  have hD : 2 ≤ D := hk.trans (hMk k)
  obtain ⟨hiC,hiF,hOrder,hLastD⟩ := stage_index_range hD
  obtain ⟨hPriceC,hPriceF,hScale,⟨hL₁,hρLast,hρG⟩,hResRate⟩ := hPk
  have hF : Measurable f := hx.comp (measurable_const.prodMk measurable_id)
  have hradPos (l : ℕ) : 0 < hlyOriginalScaleRadius ζ l := Real.exp_pos _
  have hradOne (l : ℕ) : hlyOriginalScaleRadius ζ l ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg (zero_lt_one.trans hζ).le _))
  have hradMono {m n : ℕ} (h : m ≤ n) :
      hlyOriginalScaleRadius ζ n ≤ hlyOriginalScaleRadius ζ m :=
    Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ hζ.le h))
  have hρ₀ : 0 ≤ ρ := by
    have hp : 0 < C := zero_lt_one.trans_le hC
    dsimp only [ρ,residualDyadicRadius,unitDyadicGaussianScale]
    positivity
  have hρF (c : Fin (D^5)) : ρ ≤ circumscribedRadius d (rf c) := by
    have h := hρLast.trans (hradMono (hiF c).2)
    exact h.trans (le_mul_of_one_le_left (hradPos (jf c)).le hχ)
  have hρS : ρ ≤ circumscribedRadius d S := by
    have h := hρLast.trans (hradMono hLastD)
    exact h.trans (le_mul_of_one_le_left (hradPos D).le hχ)
  have hGc (b : Fin (D^3)) :
      g (6*circumscribedRadius d (rc b)) ≤ ENNReal.ofReal Cc*ENNReal.ofReal (mc b) := by
    unfold g
    rw [show 2*(6*circumscribedRadius d (rc b)) =
      12*χ*hlyOriginalScaleRadius ζ (ic b) by dsimp only [circumscribedRadius, χ, rc]; ring]
    exact hPriceC (ic b) (hiC b).1 (hiC b).2
  have hGf (c : Fin (D^5)) :
      g (4*circumscribedRadius d (rf c)) ≤
        ENNReal.ofReal (Cf*(2:ℝ)^k)*ENNReal.ofReal (mf c) := by
    unfold g
    rw [show 2*(4*circumscribedRadius d (rf c)) =
      8*χ*hlyOriginalScaleRadius ζ (jf c) by dsimp only [circumscribedRadius, χ, rf]; ring]
    exact hPriceF (jf c) (hiF c).1 (hiF c).2
  have hGr : g ρ ≤ ENNReal.ofReal (residualGaugeRate H C d j)*
      (ENNReal.ofReal (HLYClosedDyadicStage.unitDyadicMesh j))^N :=
    literal_dyadic_residual_diameter_charge N d j hH hC hDim hρG
  have hFixed :
      ∀ i : unitDyadicCellIndex N j, ∀ s ∈ unitDyadicClosedCell i,
        ∀ t ∈ unitDyadicClosedCell i, dist (f s) (f t) ≤ ρ := by
    intro i s hs t ht
    exact hModk i s t hs ht
  obtain ⟨I0,hI0,z,r,hCover,hPos,hCapk,hSum⟩ :=
    original_two_window_residual_closed_cover f hF Rc rc mc Rf rf mf S ρ
      (fun b => Real.rpow_le_one (hradPos (ic b)).le (hradOne (ic b)) (zero_lt_one.trans hβ₁).le)
      (fun c => Real.rpow_le_one (hradPos (jf c)).le (hradOne (jf c)) (zero_lt_one.trans hβ₁).le)
      (fun b => ⟨hradPos (ic b),hradMono (hiC b).1⟩)
      (fun c => ⟨hradPos (jf c),hradMono (hiF c).1⟩)
      (fun c b => hradMono (hOrder c b))
      hρ₀ hρS hρF hFixed g (ENNReal.ofReal Cc) (ENNReal.ofReal (Cf*(2:ℝ)^k))
      (ENNReal.ofReal (residualGaugeRate H C d j)) hGc hGf hGr
  have hBadC : μ (V \ Gc) ≤ ENNReal.ofReal (hlyCoarseBadFraction D)*μ V := by
    calc
      _ = ν_c {t | ω ∈ HLYFrequencyLaw.originalGeometricWindowMiss x t H a ζ β ic k} :=
        HLYFrequencyLaw.original_window_literal_missing_volume x hx ω V H a ζ β ic k
      _ ≤ ENNReal.ofReal (hlyCoarseBadFraction D)*ν_c univ := hVk.1
      _ = _ := congrArg (fun v : ℝ≥0∞ => ENNReal.ofReal (hlyCoarseBadFraction D) * v)
        (Measure.restrict_apply_univ (μ := μ) V)
  have hBadF : μ (I \ Gf) ≤ ENNReal.ofReal (hlyFineBadFraction d D ζ)*μ I := by
    calc
      _ = ν_f {t | ω ∈ HLYFrequencyLaw.originalGeometricWindowMiss x t H a ζ β jf 0} :=
        HLYFrequencyLaw.original_window_literal_missing_volume x hx ω I H a ζ β jf 0
      _ ≤ ENNReal.ofReal (hlyFineBadFraction d D ζ)*ν_f univ := hVk.2
      _ = _ := congrArg (fun v : ℝ≥0∞ => ENNReal.ofReal (hlyFineBadFraction d D ζ) * v)
        (Measure.restrict_apply_univ (μ := μ) I)
  have hFine : ENNReal.ofReal (Cf*(2:ℝ)^k)*μ (V \ Gc) ≤ ENNReal.ofReal Cf*μ V := by
    refine (mul_le_mul_left' hBadC _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ Cf*(2:ℝ)^k)]
    apply mul_le_mul_right'
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hScale hCf
  have hResidual : ENNReal.ofReal (residualGaugeRate H C d j)*μ (I \ Gf) ≤ ENNReal.ofReal A*μ I := by
    refine (mul_le_mul_left' hBadF _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by
      have hp : 0 < C := zero_lt_one.trans_le hC
      dsimp only [residualGaugeRate]
      positivity)]
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal hResRate) _
  refine ⟨I0,hI0,z,r,hCover,hPos,?_,?_⟩
  · intro l
    refine (hCapk l).trans_eq ?_
    congr 1
    dsimp only [cap, S, D, χ, circumscribedRadius]
    ring
  · exact hSum.trans (add_le_add (add_le_add le_rfl hFine) hResidual)

end
end HLYOriginalCoverSynthesis
end CriticalRange

#print axioms CriticalRange.HLYOriginalCoverSynthesis.original_hly_eventual_finite_budget_closed_ball_covers_from_original_law
