import MuellerLaplacian
import MuellerMollify
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
open MeasureTheory Filter Set Metric InnerProductSpace ContinuousLinearMap
open scoped Topology Pointwise ENNReal
namespace MuellerPair

variable {d : ℕ}

theorem laplacian_sub_flip {φ : Euc d→ℝ} (hφ : ContDiff ℝ 2 φ) (x y : Euc d) :
    laplacian (fun z => φ (x-z)) y = laplacian φ (x-y) := by
  have ht (z : Euc d) :
      HasFDerivAt (fun s : Euc d => x-s) (-(ContinuousLinearMap.id ℝ (Euc d))) z := by
    have ha : HasFDerivAt (fun _ : Euc d => x) (0 : Euc d→L[ℝ] Euc d) z := hasFDerivAt_const x z
    simpa using ha.sub (hasFDerivAt_id z)
  have h₁ : fderiv ℝ (fun z => φ (x-z)) = fun z => -(fderiv ℝ φ (x-z)) := by
    funext z
    have h := ((hφ.differentiable (by norm_num) (x-z)).hasFDerivAt.comp z (ht z)).fderiv
    simpa only [comp_neg,comp_id,Function.comp_apply] using h
  have hd : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have h₂ : fderiv ℝ (fderiv ℝ (fun z => φ (x-z))) y = fderiv ℝ (fderiv ℝ φ) (x-y) := by
    rw [h₁]
    have h := (((hd.differentiable le_rfl (x-y)).hasFDerivAt.comp y (ht y)).neg).fderiv
    simpa only [comp_neg,comp_id,neg_neg,Function.comp_apply] using h
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only
  simp_rw [←bilinearIteratedFDerivTwo_eq_iteratedFDeriv,bilinearIteratedFDerivTwo,h₂]

noncomputable def weakPairDrift (law : ℝ→Measure (Euc d)) (V : Euc d→ℝ≥0∞)
    (φ : Euc d→ℝ) (t : ℝ) :=
  (1/2)*(∫ z,laplacian φ z ∂law t) + ∫ z,φ z ∂(law t).withDensity V

/-- Integrated compact-test form of the manuscript's pair equation (11).
The source measure includes its potentially singular diagonal part. -/
structure WeakPositivePair (T : ℝ) (V : Euc d→ℝ≥0∞) where
  law : ℝ→Measure (Euc d)
  locallyFinite : ∀ t, IsLocallyFiniteMeasure (law t)
  driftIntegrable : ∀ φ : Euc d→ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    IntervalIntegrable (weakPairDrift law V φ) volume 0 T
  integratedEq : ∀ φ : Euc d→ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → ∀ t∈Icc 0 T,
    (∫ z,φ z ∂law t)=(∫ z,φ z ∂law 0)+∫ s in (0:ℝ)..t,weakPairDrift law V φ s
  sourceFinite : ∀ φ : Euc d→ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), Integrable φ ((law t).withDensity V)

theorem WeakPositivePair.vectorEq {T : ℝ} {V : Euc d→ℝ≥0∞} (ν : WeakPositivePair T V)
    (φ : Euc d→ℝ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      HasDerivAt (fun s => ∫ z,φ z ∂ν.law s) (weakPairDrift ν.law V φ t) t := by
  have hh := ae_restrict_of_ae (s:=Ioo 0 T) (ν.driftIntegrable φ hφ hφc).ae_hasDerivAt_integral
  filter_upwards [hh,ae_restrict_mem measurableSet_Ioo] with t ht htT
  have hT : 0≤T := (htT.1.trans htT.2).le
  have hInt : t∈uIcc (0:ℝ) T := by rw [uIcc_of_le hT]; exact ⟨htT.1.le,htT.2.le⟩
  have h0 : (0:ℝ)∈uIcc (0:ℝ) T := by rw [uIcc_of_le hT]; exact ⟨le_rfl,hT⟩
  have hDer := (ht hInt 0 h0).const_add (∫ z,φ z ∂ν.law 0)
  apply hDer.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds htT.1 htT.2] with s hs
  exact ν.integratedEq φ hφ hφc s ⟨hs.1.le,hs.2.le⟩

theorem actual_mollified_pair_differential {T : ℝ} {V : Euc d→ℝ≥0∞}
    (ν : WeakPositivePair T V) {η : Euc d→ℝ} (hη : ContDiff ℝ 2 η)
    (hηc : HasCompactSupport η) (x : Euc d) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      HasDerivAt (fun s => localMollification (ν.law s) η x)
        ((1/2)*(laplacian (localMollification (ν.law t) η) x) +
          ∫ z,η (x-z) ∂(ν.law t).withDensity V) t := by
  let ψ (z : Euc d) := η (x-z)
  have hψ : ContDiff ℝ 2 ψ := hη.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hηc.comp_homeomorph (Homeomorph.subLeft x)
  filter_upwards [ν.vectorEq ψ hψ hψc] with t ht
  letI := ν.locallyFinite t
  have hh (z : Euc d) : laplacian ψ z = laplacian η (x-z) := laplacian_sub_flip hη x z
  unfold weakPairDrift at ht
  simp_rw [hh] at ht
  rw [local_mollifier_laplacian (ν.law t) hηc hη]
  exact ht

theorem actual_mollified_pair_supersolution {T : ℝ} {V : Euc d→ℝ≥0∞}
    (ν : WeakPositivePair T V) (hV : Measurable V) {η : Euc d→ℝ} (hη : ContDiff ℝ 2 η)
    (hηc : HasCompactSupport η) (hη0 : ∀ z,0≤η z) (x : Euc d) (δ L : ℝ)
    (hδ : 0≤δ) (hL : 0≤L) (hSupp : ∀ z,δ<‖z‖→η z=0)
    (W : Euc d→ℝ) (hW0 : ∀ z,0≤W z) (hW : ∀ z,ENNReal.ofReal (W z)≤V z)
    (hLip : ∀ z, |W x-W z|≤L*‖x-z‖) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (1/2)*laplacian (localMollification (ν.law t) η) x +
        (W x-L*δ)*localMollification (ν.law t) η x ≤
          deriv (fun s => localMollification (ν.law s) η x) t := by
  let ψ (z : Euc d) := η (x-z)
  have hψ : ContDiff ℝ 2 ψ := hη.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hηc.comp_homeomorph (Homeomorph.subLeft x)
  filter_upwards [actual_mollified_pair_differential ν hη hηc x,
    ν.sourceFinite ψ hψ hψc] with t ht hfi
  letI := ν.locallyFinite t
  have hi := local_mollifier_integrable (ν.law t) hηc hη.continuous x
  rw [ht.deriv]
  apply add_le_add_left
  have hm : 0≤localMollification (ν.law t) η x := integral_nonneg (fun _ => hη0 _)
  by_cases hP : 0≤W x-L*δ
  · have hme : Measurable (fun z : Euc d => ENNReal.ofReal (ψ z)) := ENNReal.measurable_ofReal.comp hψ.continuous.measurable
    apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun _ => hη0 _))).mp
    rw [ENNReal.ofReal_mul hP,
      localMollification,ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => hη0 _)),
      ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall (fun _ => hη0 _)),
      lintegral_withDensity_eq_lintegral_mul _ hV hme]
    have hh := mollifier_truncated_source_dominance (ν.law t) V W η x δ L
      hδ hL hW0 hW hLip hη0 hSupp
    simpa only [ψ,mul_comm V] using hh
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hP) hm).trans
      (integral_nonneg (fun _ => hη0 _))

end MuellerPair
