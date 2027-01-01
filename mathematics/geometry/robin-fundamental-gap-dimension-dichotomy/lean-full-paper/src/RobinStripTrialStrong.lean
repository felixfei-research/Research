import RobinStripSlab
import RobinStripTrialLimits
import RobinBoundedLimitL2
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 2200000
theorem localized_trial_strong (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (J:Set ℝ) (hJ:IsOpen J) (a b k:ℝ) {l t:ℝ} (hI:Ioo l t⊆J)
    {g:ℝ→ℝ} (hg:ContDiff ℝ ∞ g) (hgc:HasCompactSupport g) (hSupp:tsupport g⊆Ioo l t)
    (hS:∀ x∈J,∀ᶠ n in atTop,localizedAxial (K n) (β n) (hβ n) x∈Ioo (0:ℝ) 1)
    (hR:∀ x∈J,Tendsto (fun n=>localizedRoof (K n) (β n) (hβ n) x) atTop (𝓝 (a*x+b+1)))
    (hF:∀ x∈J,Tendsto (fun n=>localizedFloor (K n) (β n) (hβ n) x) atTop (𝓝 (a*x+b)))
    (hK:∀ x∈J,Tendsto (fun n=>localizedModeFrequency (K n) (β n) (hβ n) x) atTop (𝓝 k))
    (hD:∀ᵐ x ∂(volume:Measure ℝ),x∈Ioo l t→
      Tendsto (fun n=>deriv (localizedModeFrequency (K n) (β n) (hβ n)) x) atTop (𝓝 0) ∧
      Tendsto (fun n=>deriv (localizedModeMidline (K n) (β n) (hβ n)) x) atTop (𝓝 a))
    (hS':∀ n x,x∈Icc l t→localizedAxial (K n) (β n) (hβ n) x∈Ioo (0:ℝ) 1)
    (hW:∀ n x,x∈Icc l t→1/2≤localizedWidth (K n) (β n) (hβ n) x)
    {C:ℝ} (hC:0≤C)
    (hDer:∀ n,∀ᵐ x ∂(volume:Measure ℝ),x∈Ioo l t→
      DifferentiableAt ℝ (localizedRoof (K n) (β n) (hβ n)) x ∧ DifferentiableAt ℝ (localizedFloor (K n) (β n) (hβ n)) x ∧
      |deriv (localizedRoof (K n) (β n) (hβ n)) x|≤C ∧ |deriv (localizedFloor (K n) (β n) (hβ n)) x|≤C)
    (v:∀ n,H1 (localizedRegion (K n) (β n) (hβ n)))
    (hm:∀ n,(globalH1Mass (localizedRegion (K n) (β n) (hβ n)) (v n):Point 2→ℝ)=ᵐ[volume]
      (localizedRegion (K n) (β n) (hβ n)).carrier.indicator (localizedModeTrial (K n) (β n) (hβ n) g))
    (hp:∀ n,(globalPartial (localizedRegion (K n) (β n) (hβ n)) (v n) 0:Point 2→ℝ)=ᵐ[volume]
      (localizedRegion (K n) (β n) (hβ n)).carrier.indicator (localizedModeAxial (K n) (β n) (hβ n) g)) :
    ∃ V W:Lp ℝ 2 (volume:Measure (Point 2)),(V:Point 2→ℝ)=ᵐ[volume] stripTrialMass J a b k g ∧
      (W:Point 2→ℝ)=ᵐ[volume] stripTrialAxial J a b k g ∧
      Tendsto (fun n=>globalH1Mass (localizedRegion (K n) (β n) (hβ n)) (v n)) atTop (𝓝 V) ∧
      Tendsto (fun n=>globalPartial (localizedRegion (K n) (β n) (hβ n)) (v n) 0) atTop (𝓝 W) := by
  let S:=stripSlab l t
  have hSComp:=strip_slab_compact l t
  obtain ⟨G,hG,hGb⟩:=continuous_compact_abs_bound hg.continuous hgc
  have hdC:HasCompactSupport (deriv g):=HasCompactSupport.of_support_subset_isCompact hgc support_deriv_subset
  obtain ⟨D,hDb0,hDb⟩:=continuous_compact_abs_bound (hg.continuous_deriv (by simp)) hdC
  let U (n:ℕ):=globalH1Mass (localizedRegion (K n) (β n) (hβ n)) (v n)
  let P (n:ℕ):=globalPartial (localizedRegion (K n) (β n) (hβ n)) (v n) 0
  have h0 (x:ℝ) (hx:x∉Ioo l t):g x=0 ∧ deriv g x=0:=
    ⟨Function.notMem_support.mp (fun h=>hx (hSupp (subset_tsupport _ h))),Function.notMem_support.mp (fun h=>hx (hSupp (support_deriv_subset h)))⟩
  have hBound (n:ℕ):∀ᵐ z ∂(volume:Measure (Point 2)),(|U n z|≤G ∧ (z∉S→U n z=0)) ∧
      (|P n z|≤D+G*(34*π*C) ∧ (z∉S→P n z=0)):=by
    filter_upwards [hm n,hp n,plane_x_ae (hDer n)] with z hu hv hDer
    change U n z=_ at hu
    change P n z=_ at hv
    rw [hu,hv]
    by_cases hZ:z∈(localizedRegion (K n) (β n) (hβ n)).carrier
    · rw [indicator_of_mem hZ,indicator_of_mem hZ]
      have hY:= (localized_region_box (K n) (hβ n) hZ).2
      by_cases hx:euclideanX z∈Ioo l t
      · have hX:Ioo l t⊆Icc l t:=Ioo_subset_Icc_self
        have hGph:=(localized_graphs_on_interval (K n) (hβ n) (hS' n)).2.2 _ (hX hx)
        have hM:|localizedModeMidline (K n) (β n) (hβ n) (euclideanX z)|≤1:=by
          unfold localizedModeMidline
          exact abs_le.mpr ⟨by linarith [hGph.1,hGph.2.2.1],by linarith [hGph.2.1,hGph.2.2.2]⟩
        have hA:=localized_trial_axial_bound (K n) (hβ n) hG hDb0 hC (hW n _ (hX hx)) hY hM (hGb _) (hDb _)
          (hDer hx).1 (hDer hx).2.1 (hDer hx).2.2.1 (hDer hx).2.2.2
        have hM':|localizedModeTrial (K n) (β n) (hβ n) g z|≤G:=by
          unfold localizedModeTrial
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hGb _)
        exact ⟨⟨hM',fun h=>False.elim (h ⟨hX hx,hY⟩)⟩,⟨hA,fun h=>False.elim (h ⟨hX hx,hY⟩)⟩⟩
      · simp [localizedModeTrial,localizedModeAxial,(h0 _ hx).1,(h0 _ hx).2,hG,show 0≤D+G*(34*π*C) by positivity]
    · simp [indicator_of_notMem hZ,hG,show 0≤D+G*(34*π*C) by positivity]
  have hPoint:=strip_trial_pointwise K β hβ J a b k hI hSupp hS hR hF hK hD
  have hAE:∀ᵐ z ∂(volume:Measure (Point 2)),Tendsto (fun n=>U n z) atTop (𝓝 (stripTrialMass J a b k g z)) ∧
      Tendsto (fun n=>P n z) atTop (𝓝 (stripTrialAxial J a b k g z)):=by
    filter_upwards [hPoint,ae_all_iff.mpr hm,ae_all_iff.mpr hp] with z hz hm hp
    exact ⟨hz.1.congr (fun n=>(hm n).symm),hz.2.congr (fun n=>(hp n).symm)⟩
  have hPhase:Continuous (fun z:Point 2=>k*(euclideanY z-(a*euclideanX z+b+1/2))):=
    continuous_const.mul (euclideanY_lipschitz.continuous.sub (((continuous_const.mul euclideanX_lipschitz.continuous).add continuous_const).add continuous_const))
  have hCos:Continuous (stripMode a b k):=continuous_cos.comp hPhase
  have hSin:Continuous (fun z:Point 2=>sin (k*(euclideanY z-(a*euclideanX z+b+1/2)))):=continuous_sin.comp hPhase
  have hVm:Measurable (stripTrialMass J a b k g):=
    ((hg.continuous.comp euclideanX_lipschitz.continuous).mul hCos).measurable.indicator (limit_strip_open hJ a b).measurableSet
  have hWm:Measurable (stripTrialAxial J a b k g):=
    (((hg.continuous_deriv (by simp)).comp euclideanX_lipschitz.continuous |>.mul hCos).add
      ((continuous_const.mul (hg.continuous.comp euclideanX_lipschitz.continuous)).mul hSin)).measurable.indicator (limit_strip_open hJ a b).measurableSet
  obtain ⟨V,hV,hVT⟩:=bounded_limit_L2 volume hSComp.measurableSet hSComp.measure_lt_top U hVm.aestronglyMeasurable hG
    (fun n=>(hBound n).mono fun _ h=>h.1) (hAE.mono fun _ h=>h.1)
  obtain ⟨W,hW,hWT⟩:=bounded_limit_L2 volume hSComp.measurableSet hSComp.measure_lt_top P hWm.aestronglyMeasurable
    (show 0≤D+G*(34*π*C) by positivity) (fun n=>(hBound n).mono fun _ h=>h.2) (hAE.mono fun _ h=>h.2)
  exact ⟨V,W,hV,hW,hVT,hWT⟩
#print axioms localized_trial_strong
end RobinFull
