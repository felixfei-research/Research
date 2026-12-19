import MuellerActualCompactControl
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ENNReal
namespace MuellerMartingale
noncomputable section
open MuellerPair
variable {d : ℕ}

theorem continuous_laplacian_C2 {f : Euc d → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (laplacian f) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  fun_prop (disch := exact hf.continuous_iteratedFDeriv le_rfl)

theorem laplacian_support_subset_tsupport (f : Euc d → ℝ) :
    Function.support (laplacian f) ⊆ tsupport f := by
  intro z hz
  by_contra h
  have hN : (tsupport f)ᶜ ∈ 𝓝 z := isClosed_closure.isOpen_compl.mem_nhds h
  have hZ : f =ᶠ[𝓝 z] (0 : Euc d → ℝ) :=
    (show Filter.Eventually (fun x => x ∉ tsupport f) (𝓝 z) from hN).mono fun x hx => Function.notMem_support.1 (fun hm => hx (subset_tsupport f hm))
  apply hz
  rw [(laplacian_congr_nhds hZ).eq_of_nhds,laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  change (∑ i, iteratedFDeriv ℝ 2 (fun _ : Euc d => (0:ℝ)) z _) = 0
  simp

theorem continuous_support_norm_bound {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ} (hf : Continuous f)
    {K : Set Y} (hK : IsCompact K) (hs : Function.support f ⊆ K) :
    ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C := by
  obtain ⟨C,hC⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1 (hK.image hf).isBounded
  refine ⟨max C 0,?_⟩
  intro z
  by_cases hz : z ∈ K
  · have h := hC ⟨z,hz,rfl⟩
    exact (by simpa [Metric.mem_closedBall,dist_zero_right] using h : ‖f z‖ ≤ C).trans (le_max_left _ _)
  · have h : f z = 0 := Function.notMem_support.1 (fun hp => hz (hs hp))
    simp [h]

theorem actual_pair_drift_and_source_from_compact_time_mass
    (law : ℝ → Measure (PairE (d:=d))) (V : PairE (d:=d) → ℝ≥0∞)
    {T : ℝ} (hT : 0 ≤ T)
    (hLaw : Measurable law) (hSrc : Measurable fun s => (law s).withDensity V)
    (hMass : ∀ K, IsCompact K → ((timeMeasure T).bind law) K < ⊤)
    (hEnergy : ∀ K, IsCompact K →
      ((timeMeasure T).bind (fun s => (law s).withDensity V)) K < ⊤)
    (φ : PairE (d:=d) → ℝ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    IntervalIntegrable (weakPairDrift law V φ) volume 0 T ∧
      ∀ᵐ s ∂volume.restrict (Ioo 0 T), Integrable φ ((law s).withDensity V) := by
  let K := tsupport φ
  have hK : IsCompact K := hφc
  have hMk : MeasurableSet K := isClosed_closure.measurableSet
  have hD := continuous_laplacian_C2 hφ
  have hSupport := laplacian_support_subset_tsupport φ
  obtain ⟨C,hC⟩ := continuous_support_norm_bound hφ.continuous hK (subset_tsupport φ)
  obtain ⟨D,hD'⟩ := continuous_support_norm_bound hD hK hSupport
  have hKinteg := compact_kernel_support_integrals (timeMeasure T) law hLaw K hMk
    (hMass K hK) (laplacian φ) hD.measurable hSupport D hD'
  have hPinteg := compact_kernel_support_integrals (timeMeasure T) (fun s => (law s).withDensity V)
    hSrc K hMk (hEnergy K hK) φ hφ.continuous.measurable (subset_tsupport φ) C hC
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact (hKinteg.2.2.1.const_mul (1/2)).add hPinteg.2.2.1
  · exact (ae_mono (Measure.restrict_mono (Ioo_subset_Ioc_self (a := (0:ℝ)) (b := T)) le_rfl))
      hPinteg.2.1

/-- Fixed-support density for the test function and its Laplacian. This is a
deterministic approximation property, with no moment equation as input. -/
structure TensorTestApproximation (φ : PairE (d:=d) → ℝ) where
  K : Set (PairE (d:=d))
  compact : IsCompact K
  N : ℕ → ℕ
  f : ∀ n : ℕ, Fin (N n) → Euc d → ℝ
  g : ∀ n : ℕ, Fin (N n) → Euc d → ℝ
  smoothF : ∀ n i, ContDiff ℝ 2 (f n i)
  smoothG : ∀ n i, ContDiff ℝ 2 (g n i)
  compactF : ∀ n i, HasCompactSupport (f n i)
  compactG : ∀ n i, HasCompactSupport (g n i)
  tensorSupport : ∀ n i, Function.support (physicallyNormalizedTensor (f n i) (g n i)) ⊆ K
  limitSupport : tsupport φ ⊆ K
  C : ℝ
  D : ℝ
  norm : ∀ n z, ‖∑ i, physicallyNormalizedTensor (f n i) (g n i) z‖ ≤ C
  lapNorm : ∀ n z, ‖laplacian (∑ i,physicallyNormalizedTensor (f n i) (g n i)) z‖ ≤ D
  limit : ∀ z, Tendsto (fun n => ∑ i,physicallyNormalizedTensor (f n i) (g n i) z) atTop (𝓝 (φ z))
  lapLimit : ∀ z, Tendsto (fun n => laplacian (∑ i,physicallyNormalizedTensor (f n i) (g n i)) z)
      atTop (𝓝 (laplacian φ z))

theorem unrestricted_test_equation_of_tensor_tests
    (ρ₀ ρt ρkin ρpot : Measure (PairE (d:=d)))
    (φ : PairE (d:=d) → ℝ) (hφ : ContDiff ℝ 2 φ) (J : TensorTestApproximation φ)
    (h₀ : ρ₀ J.K < ⊤) (ht : ρt J.K < ⊤) (hk : ρkin J.K < ⊤) (hp : ρpot J.K < ⊤)
    (hTensor : ∀ (f g : Euc d → ℝ), ContDiff ℝ 2 f → ContDiff ℝ 2 g →
      HasCompactSupport f → HasCompactSupport g → finiteMeasureEquation ρ₀ ρt ρkin ρpot
        (physicallyNormalizedTensor f g)) :
    finiteMeasureEquation ρ₀ ρt ρkin ρpot φ := by
  let K := J.K
  have hK : MeasurableSet K := J.compact.isClosed.measurableSet
  have hRestrict (m : Measure (PairE (d:=d))) (h : m K < ⊤) :
      IsFiniteMeasure (m.restrict K) := ⟨by rwa [Measure.restrict_apply MeasurableSet.univ,univ_inter]⟩
  letI := hRestrict ρ₀ h₀
  letI := hRestrict ρt ht
  letI := hRestrict ρkin hk
  letI := hRestrict ρpot hp
  have hLapSupport {f : PairE (d:=d) → ℝ} (h : Function.support f ⊆ K) :
      Function.support (laplacian f) ⊆ K :=
    (laplacian_support_subset_tsupport f).trans (closure_minimal h J.compact.isClosed)
  have hInt (m : Measure (PairE (d:=d))) (f : PairE (d:=d) → ℝ) (hf : Continuous f)
      (hs : Function.support f ⊆ K) :
      ∫ y,f y ∂m.restrict K = ∫ y,f y ∂m :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => Function.notMem_support.1 (fun hy' => hy (hs hy')))
  have hTransfer (f : PairE (d:=d) → ℝ) (hf : ContDiff ℝ 2 f)
      (hs : Function.support f ⊆ K) :
      finiteMeasureEquation (ρ₀.restrict K) (ρt.restrict K) (ρkin.restrict K) (ρpot.restrict K) f ↔
      finiteMeasureEquation ρ₀ ρt ρkin ρpot f := by
    unfold finiteMeasureEquation
    rw [hInt ρ₀ f hf.continuous hs,hInt ρt f hf.continuous hs,hInt ρpot f hf.continuous hs,
      hInt ρkin (laplacian f) (continuous_laplacian_C2 hf) (hLapSupport hs)]
  let F (n : ℕ) (i : Fin (J.N n)) := physicallyNormalizedTensor (J.f n i) (J.g n i)
  have sm (n : ℕ) (i : Fin (J.N n)) : ContDiff ℝ 2 (F n i) :=
    normalized_tensor_smooth _ _ (J.smoothF n i) (J.smoothG n i)
  have hIF (m : Measure (PairE (d:=d))) [IsFiniteMeasure (m.restrict K)]
      (f : PairE (d:=d) → ℝ) (hf : Continuous f) (hs : Function.support f ⊆ K) :
      Integrable f (m.restrict K) := by
    obtain ⟨C,hC⟩ := continuous_support_norm_bound hf J.compact hs
    exact (integrable_const C).mono' hf.measurable.aestronglyMeasurable (Eventually.of_forall hC)
  let a (n : ℕ) : PairE (d:=d) → ℝ := ∑ i,F n i
  have hAC (n : ℕ) : ContDiff ℝ 2 (a n) := by
    convert ContDiff.sum (s := (Finset.univ : Finset (Fin (J.N n)))) (fun i _ => sm n i) using 1
    funext z
    simp [a,F,Finset.sum_apply]
  have hB := finite_measure_equation_under_tensor_density (ρ₀.restrict K) (ρt.restrict K)
    (ρkin.restrict K) (ρpot.restrict K) φ J.N J.f J.g J.smoothF J.smoothG
    (fun n i => hIF ρ₀ _ (sm n i).continuous (J.tensorSupport n i))
    (fun n i => hIF ρt _ (sm n i).continuous (J.tensorSupport n i))
    (fun n i => hIF ρkin _ (continuous_laplacian_C2 (sm n i)) (hLapSupport (J.tensorSupport n i)))
    (fun n i => hIF ρpot _ (sm n i).continuous (J.tensorSupport n i))
    (fun n i => (hTransfer _ (sm n i) (J.tensorSupport n i)).2
      (hTensor _ _ (J.smoothF n i) (J.smoothG n i) (J.compactF n i) (J.compactG n i)))
    a (fun _ => rfl) (fun n => (continuous_laplacian_C2 (hAC n)).measurable)
    J.C J.D (by simpa only [a,F,Finset.sum_apply] using J.norm) J.lapNorm
    (by simpa only [a,F,Finset.sum_apply] using J.limit) J.lapLimit
  exact (hTransfer φ hφ ((subset_tsupport φ).trans J.limitSupport)).1 hB

theorem time_mix_mass_mono {V : Type*} [MeasurableSpace V] (ν : ℝ → Measure V)
    (hν : Measurable ν) {K : Set V} (hK : MeasurableSet K) {t T : ℝ} (ht : t ≤ T) :
    ((timeMeasure t).bind ν) K ≤ ((timeMeasure T).bind ν) K := by
  rw [Measure.bind_apply hK hν.aemeasurable,Measure.bind_apply hK hν.aemeasurable]
  exact lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl) le_rfl

def TensorDensityForPair (d : ℕ) : Prop :=
  ∀ φ : PairE (d:=d) → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    Nonempty (TensorTestApproximation φ)

/-- Consume only genuine tensor evolutions and the classical approximation
property; output is the all-C²-test record used by the published proof. -/
def assemble_actual_weak_pair
    (law : ℝ → Measure (PairE (d:=d))) (V : PairE (d:=d) → ℝ≥0∞)
    {T : ℝ} (hT : 0 ≤ T) (hLaw : Measurable law) (hSrc : Measurable fun s => (law s).withDensity V)
    (hKinetic : ∀ K, IsCompact K → ((timeMeasure T).bind law) K < ⊤)
    (hPotential : ∀ K, IsCompact K → ((timeMeasure T).bind (fun s => (law s).withDensity V)) K < ⊤)
    (hTime : ∀ s K, IsCompact K → law s K < ⊤)
    (hDense : TensorDensityForPair d)
    (hTensor : ∀ (f g : Euc d → ℝ), ContDiff ℝ 2 f → ContDiff ℝ 2 g →
      HasCompactSupport f → HasCompactSupport g → ∀ t∈Icc 0 T,
      finiteMeasureEquation (law 0) (law t) ((timeMeasure t).bind law)
        ((timeMeasure t).bind (fun s => (law s).withDensity V)) (physicallyNormalizedTensor f g)) :
    WeakPositivePair T V where
  law := law
  locallyFinite s := by
    letI : IsFiniteMeasureOnCompacts (law s) := ⟨fun K hK => hTime s K hK⟩
    infer_instance
  driftIntegrable φ hf hc :=
    (actual_pair_drift_and_source_from_compact_time_mass law V hT hLaw hSrc hKinetic hPotential φ hf hc).1
  sourceFinite φ hf hc :=
    (actual_pair_drift_and_source_from_compact_time_mass law V hT hLaw hSrc hKinetic hPotential φ hf hc).2
  integratedEq φ hf hc t ht := by
    let J := Classical.choice (hDense φ hf hc)
    have hk := (time_mix_mass_mono law hLaw J.compact.isClosed.measurableSet ht.2).trans_lt
      (hKinetic J.K J.compact)
    have hp := (time_mix_mass_mono _ hSrc J.compact.isClosed.measurableSet ht.2).trans_lt
      (hPotential J.K J.compact)
    have he := unrestricted_test_equation_of_tensor_tests (law 0) (law t)
      ((timeMeasure t).bind law) ((timeMeasure t).bind (fun s => (law s).withDensity V)) φ hf J
      (hTime 0 J.K J.compact) (hTime t J.K J.compact) hk hp
      (fun f g hf hg hfc hgc => hTensor f g hf hg hfc hgc t ht)
    have hs := (subset_tsupport φ).trans J.limitSupport
    have hks := (laplacian_support_subset_tsupport φ).trans J.limitSupport
    have hLc := continuous_laplacian_C2 hf
    obtain ⟨C,hC⟩ := continuous_support_norm_bound hf.continuous J.compact hs
    obtain ⟨D,hD⟩ := continuous_support_norm_bound hLc J.compact hks
    have hkI := compact_kernel_support_integrals (timeMeasure t) law hLaw J.K
      J.compact.isClosed.measurableSet hk (laplacian φ) hLc.measurable hks D hD
    have hpI := compact_kernel_support_integrals (timeMeasure t) _ hSrc J.K
      J.compact.isClosed.measurableSet hp φ hf.continuous.measurable hs C hC
    unfold finiteMeasureEquation at he
    rw [hkI.2.2.2,hpI.2.2.2] at he
    rw [intervalIntegral.integral_of_le ht.1]
    unfold weakPairDrift
    change _ = _ + ∫ s,(1/2)*(∫ z,laplacian φ z ∂law s) +
      ∫ z,φ z ∂(law s).withDensity V ∂timeMeasure t
    rw [integral_add (hkI.2.2.1.const_mul (1/2)) hpI.2.2.1,integral_const_mul]
    simpa only [add_assoc] using he

#print axioms assemble_actual_weak_pair
#print axioms unrestricted_test_equation_of_tensor_tests
#print axioms actual_pair_drift_and_source_from_compact_time_mass
end
end MuellerMartingale
