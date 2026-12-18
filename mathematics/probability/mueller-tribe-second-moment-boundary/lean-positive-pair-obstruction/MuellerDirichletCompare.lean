import MuellerWeakPair
open Set Metric MeasureTheory Filter InnerProductSpace
open scoped Topology ENNReal
namespace MuellerPair
variable {d : ℕ}

theorem local_mollification_smooth₂ (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν]
    {η : Euc d → ℝ} (hc : HasCompactSupport η) (hη : ContDiff ℝ 3 η) :
    ContDiff ℝ 2 (localMollification ν η) := by
  -- Smoothness in space of the concrete convolution follows by differentiating twice
  -- and using one further derivative to certify continuity of the second.
  rw [show (2:WithTop ℕ∞)=1+1 by norm_num,contDiff_succ_iff_fderiv]
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hD₂ : ContDiff ℝ 2 (fderiv ℝ η) := hη.fderiv_right (by norm_num)
  have hD₁ : ContDiff ℝ 1 (fderiv ℝ η) := hD₂.of_le (by norm_num)
  refine ⟨fun x => (local_mollifier_derivative ν hc hη1 x).differentiableAt, by norm_num,?_⟩
  rw [show fderiv ℝ (localMollification ν η) = localMollification ν (fderiv ℝ η) from
      funext (fun x => (local_mollifier_derivative ν hc hη1 x).fderiv),contDiff_one_iff_fderiv]
  refine ⟨fun x => (local_mollifier_derivative ν (hc.fderiv ℝ) hD₁ x).differentiableAt,?_⟩
  rw [show fderiv ℝ (localMollification ν (fderiv ℝ η)) = localMollification ν (fderiv ℝ (fderiv ℝ η)) from
      funext (fun x => (local_mollifier_derivative ν (hc.fderiv ℝ) hD₁ x).fderiv)]
  apply continuous_iff_continuousAt.mpr
  exact (fun x => (local_mollifier_derivative ν ((hc.fderiv ℝ).fderiv ℝ)
    (hD₂.fderiv_right (by norm_num)) x).continuousAt)

theorem local_mollification_time_trace {T : ℝ} {V : Euc d→ℝ≥0∞}
    (ν : WeakPositivePair T V) {η : Euc d→ℝ} (hη : ContDiff ℝ 2 η)
    (hηc : HasCompactSupport η) (x : Euc d) (hT : 0≤T) :
    ContinuousOn (fun s => localMollification (ν.law s) η x) (Icc 0 T) := by
  let ψ (z : Euc d) := η (x-z)
  have hψ : ContDiff ℝ 2 ψ := hη.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hηc.comp_homeomorph (Homeomorph.subLeft x)
  have hPrim := intervalIntegral.continuousOn_primitive_interval' (ν.driftIntegrable ψ hψ hψc) left_mem_uIcc
  rw [uIcc_of_le hT] at hPrim
  have hc : ContinuousOn (fun t => (∫ z,ψ z ∂ν.law 0) +
      ∫ s in (0:ℝ)..t,weakPairDrift ν.law V ψ s) (Icc 0 T) :=
    continuous_const.continuousOn.add hPrim
  exact hc.congr (fun s hs => ν.integratedEq ψ hψ hψc s hs)

/-- Joint regularity used by the deterministic scalar parabolic maximum principle.
The time modulus is dominated on each compact spatial set by a single integrable
function. In particular, no pointwise-in-space exceptional sets are used as a
substitute for energy regularity. -/
structure MollifiedEnergyRegularity (u : ℝ → Euc d → ℝ) (T : ℝ) : Prop where
  jointValue : ContinuousOn (fun z : ℝ × Euc d => u z.1 z.2) ((Icc 0 T) ×ˢ univ)
  jointLaplacian : ContinuousOn (fun z : ℝ × Euc d => laplacian (u z.1) z.2)
    ((Icc 0 T) ×ˢ univ)
  timeModulus : ∀ C : Set (Euc d), IsCompact C → ∃ b : ℝ → ℝ,
    IntervalIntegrable b volume 0 T ∧
    ∀ x ∈ C, ∀ a ∈ Icc 0 T, ∀ s ∈ Icc 0 T, a ≤ s →
      |u s x - u a x| ≤ ∫ r in a..s, b r

/-- Classical bounded-potential Dirichlet heat facts used here. The maximum principle is
for real functions with nonnegative boundary and initial ordering, not for a measure law. -/
structure ClassicalDirichletHeat (Ω : Set (Euc d)) (W : Euc d→ℝ) (T : ℝ) where
  evolve : ℝ→(Euc d→ℝ)→Euc d→ℝ
  outputContinuous : ∀ {g : Euc d→ℝ}, Continuous g → HasCompactSupport g →
    ∀ t>0, Continuous (evolve t g) ∧ HasCompactSupport (evolve t g)
  symmetric : ∀ {f g : Euc d→ℝ}, Continuous f → HasCompactSupport f →
    Continuous g → HasCompactSupport g → ∀ t>0,
      (∫ x,evolve t g x*f x) = ∫ x,g x*evolve t f x
  weakMaximum : ∀ (u : ℝ→Euc d→ℝ) (g : Euc d→ℝ) (ℓ : ℝ), 0≤ℓ →
    Continuous g → HasCompactSupport g → ∀ (t : ℝ), 0<t → t≤T →
    MollifiedEnergyRegularity u T →
    (∀ s∈Icc 0 T, ContDiff ℝ 2 (u s)) →
    (∀ x∈closure Ω, ContinuousOn (fun s => u s x) (Icc 0 T)) →
    (∀ x∈Ω, ∃ G : ℝ→ℝ, IntervalIntegrable G volume 0 T ∧
      ∀ s∈Icc 0 T, u s x=u 0 x+∫ a in (0:ℝ)..s,G a) →
    (∀ x∈Ω, ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      (1/2)*laplacian (u s) x+(W x-ℓ)*u s x≤deriv (fun a=>u a x) s) →
    (∀ s∈Icc 0 T,∀ x∈frontier Ω,0≤u s x) →
    (∀ x∈Ω,g x≤u 0 x) →
    ∀ x∈Ω, Real.exp (-ℓ*t)*evolve t g x≤u t x

/-- The usual compact-test approximation property of a normalized smooth approximate identity. -/
structure CompactMollifierFamily where
  kernel : ℝ→Euc d→ℝ
  smooth : ∀ ε>0,ContDiff ℝ 3 (kernel ε)
  compact : ∀ ε>0,HasCompactSupport (kernel ε)
  nonnegative : ∀ ε>0,∀ x,0≤kernel ε x
  supportRadius : ∀ ε>0,∀ x,ε<‖x‖→kernel ε x=0
  energyRegularization : ∀ {T : ℝ} {V : Euc d → ℝ≥0∞}, 0 ≤ T → Measurable V →
    (ν : WeakPositivePair T V) → ∀ ε > 0,
      MollifiedEnergyRegularity (fun s => localMollification (ν.law s) (kernel ε)) T
  compactLimit : ∀ (m : Measure (Euc d)) [IsLocallyFiniteMeasure m]
    (f : Euc d→ℝ), Continuous f → HasCompactSupport f →
      Tendsto (fun ε => ∫ x,localMollification m (kernel ε) x * f x) (𝓝[>] 0)
        (𝓝 (∫ x,f x ∂m))

theorem actual_dirichlet_pair_compact_cutoff {T : ℝ} {V : Euc d→ℝ≥0∞}
    (ν : WeakPositivePair T V) (hV : Measurable V) (K : CompactMollifierFamily (d:=d))
    {Ω : Set (Euc d)} {W : Euc d→ℝ} (H : ClassicalDirichletHeat Ω W T)
    (hW0 : ∀ x,0≤W x) (hW : ∀ x,ENNReal.ofReal (W x)≤V x) {L : ℝ} (hL : 0≤L)
    (hLip : ∀ x z,|W x-W z|≤L*‖x-z‖) {t : ℝ} (ht : 0<t) (htT : t≤T)
    {f χ : Euc d→ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ x,0≤f x) (hfo : Function.support f⊆Ω)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχ0 : ∀ x,0≤χ x) (hχ1 : ∀ x,χ x≤1) :
    (∫ x,χ x*H.evolve t f x ∂ν.law 0) ≤ ∫ x,f x ∂ν.law t := by
  have hpair : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    Real.exp (-(L*ε)*t)*(∫ x,localMollification (ν.law 0) (K.kernel ε) x *
      (χ x*H.evolve t f x)) ≤ ∫ x,localMollification (ν.law t) (K.kernel ε) x*f x := by
    filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] 0,0<ε from self_mem_nhdsWithin] with ε hε
    let η := K.kernel ε
    let u s := localMollification (ν.law s) η
    let g x := χ x*u 0 x
    have hη := K.smooth ε hε
    have hηc := K.compact ε hε
    have hη0 := K.nonnegative ε hε
    have hu (s : ℝ) : ContDiff ℝ 2 (u s) := by
      letI := ν.locallyFinite s
      exact local_mollification_smooth₂ _ hηc hη
    have hUC (s : ℝ) : Continuous (u s) := (hu s).continuous
    have hUN (s : ℝ) (x : Euc d) : 0≤u s x := integral_nonneg (fun _ => hη0 _)
    have hg : Continuous g := hχ.mul (hUC 0)
    have hgc : HasCompactSupport g := hχc.mul_right
    have hPrim (x : Euc d) : ∃ G : ℝ→ℝ, IntervalIntegrable G volume 0 T ∧
        ∀ s∈Icc 0 T,u s x=u 0 x+∫ a in (0:ℝ)..s,G a := by
      let ψ z := η (x-z)
      have hp : ContDiff ℝ 2 ψ := (hη.of_le (by norm_num : (2:WithTop ℕ∞)≤3)).comp
        (contDiff_const.sub contDiff_id)
      have hpc : HasCompactSupport ψ := hηc.comp_homeomorph (Homeomorph.subLeft x)
      exact ⟨weakPairDrift ν.law V ψ,ν.driftIntegrable ψ hp hpc,
        ν.integratedEq ψ hp hpc⟩
    have hSuper (x : Euc d) := actual_mollified_pair_supersolution ν hV
      (hη.of_le (by norm_num : (2:WithTop ℕ∞)≤3)) hηc hη0 x ε L hε.le hL
      (K.supportRadius ε hε) W hW0 hW (hLip x)
    have hComp := H.weakMaximum u g (L*ε) (mul_nonneg hL hε.le) hg hgc t ht htT
      (K.energyRegularization (ht.le.trans htT) hV ν ε hε)
      (fun s _ => hu s)
      (fun x _ => local_mollification_time_trace ν (hη.of_le (by norm_num)) hηc x (ht.le.trans htT))
      (fun x _ => hPrim x) (fun x _ => hSuper x)
      (fun s _ x _ => hUN s x)
      (fun x _ => mul_le_of_le_one_left (hUN 0 x) (hχ1 x))
    have hP : (∫ x,Real.exp (-(L*ε)*t)*(H.evolve t g x*f x))≤∫ x,u t x*f x := by
      have hi : Integrable (fun x => H.evolve t g x*f x) volume :=
        ((H.outputContinuous hg hgc t ht).1.mul hf).integrable_of_hasCompactSupport hfc.mul_left
      have hj : Integrable (fun x => u t x*f x) volume :=
        ((hUC t).mul hf).integrable_of_hasCompactSupport hfc.mul_left
      refine integral_mono (hi.const_mul _) hj (fun x => ?_)
      by_cases hx : x∈Function.support f
      · rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (hComp x (hfo hx)) (hf0 x)
      · simp [Function.notMem_support.mp hx]
    rw [integral_const_mul,H.symmetric hf hfc hg hgc t ht] at hP
    simpa [u,g,η,mul_assoc,mul_left_comm,mul_comm] using hP
  have hfH : Continuous (H.evolve t f) := (H.outputContinuous hf hfc t ht).1
  letI : IsLocallyFiniteMeasure (ν.law 0) := ν.locallyFinite 0
  letI : IsLocallyFiniteMeasure (ν.law t) := ν.locallyFinite t
  have h0 := K.compactLimit (ν.law 0) (fun x => χ x*H.evolve t f x) (hχ.mul hfH) hχc.mul_right
  have h1 := K.compactLimit (ν.law t) f hf hfc
  have he : Tendsto (fun ε : ℝ => Real.exp (-(L*ε)*t)) (𝓝[>] 0) (𝓝 1) := by
    have hh : Continuous (fun ε : ℝ => Real.exp (-(L*ε)*t)) := by fun_prop
    have hd := hh.continuousAt.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)
    change Tendsto _ _ (𝓝 (Real.exp (-(L*0)*t))) at hd
    simpa only [mul_zero,neg_zero,zero_mul,Real.exp_zero] using hd
  exact le_of_tendsto_of_tendsto (by simpa using he.mul h0) h1 hpair

end MuellerPair
