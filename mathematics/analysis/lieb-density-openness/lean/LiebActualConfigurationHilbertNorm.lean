import LiebActualConfigurationLineSplit

/-! Actual physical configuration Hilbert-norm chain rule and
zero-set locality. The compact-C1 Sobolev approximation is sliced
through a genuine Lebesgue product split; common strong L2
subsequences give the already-proved real-line Hilbert locality and
norm derivative, then genuine Fubini gives the full weak graph. -/
set_option maxHeartbeats 3400000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Q" => ((Fin N→E)×(Fin d→ℝ))
local notation "I" => (Fin (N+1)×Fin (d+1))

structure ActualPhysicalConfigApprox (N d : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  value : (Fin (N+1)→Fin (d+1)→ℝ)→H
  jet : (Fin (N+1)×Fin (d+1))→(Fin (N+1)→Fin (d+1)→ℝ)→H
  approx : ℕ→(Fin (N+1)→Fin (d+1)→ℝ)→H
  approxJet : ℕ→(Fin (N+1)×Fin (d+1))→(Fin (N+1)→Fin (d+1)→ℝ)→H
  valueMem : MemLp value 2
  jetMem : ∀ i,MemLp (jet i) 2
  approxContinuous : ∀ k,Continuous (approx k)
  approxJetContinuous : ∀ k i,Continuous (approxJet k i)
  approxCompact : ∀ k,HasCompactSupport (approx k)
  approxJetCompact : ∀ k i,HasCompactSupport (approxJet k i)
  approxDerivative : ∀ k (i : Fin (N+1)×Fin (d+1)) Y z t,
    HasDerivAt (fun s=>approx k (i.1.insertNth (i.2.insertNth s z) Y))
      (approxJet k i (i.1.insertNth (i.2.insertNth t z) Y)) t
  approxStrong : Tendsto (fun k=>∫ x,‖approx k x-value x‖^2) atTop (𝓝 0)
  approxJetStrong : ∀ i,Tendsto (fun k=>∫ x,‖approxJet k i x-jet i x‖^2) atTop (𝓝 0)

def ActualPhysicalConfigApprox.root (F : ActualPhysicalConfigApprox N d H) (x : X) := ‖F.value x‖
def ActualPhysicalConfigApprox.rootJet (F : ActualPhysicalConfigApprox N d H) (i : I) (x : X) :=
  inner ℝ (actualHilbertDirection (F.value x)) (F.jet i x)

theorem actual_configuration_norm_memLp (F : ActualPhysicalConfigApprox N d H) :
    MemLp F.root 2 ∧ ∀ i,MemLp (F.rootJet i) 2 := by
  exact ⟨F.valueMem.norm,fun i=>actual_Hilbert_unit_slot_memLp volume _ (F.jet i)
    (actual_Hilbert_direction_measurable volume F.value F.valueMem.aestronglyMeasurable)
    (fun x=>actual_Hilbert_direction_bound (F.value x)) (F.jetMem i)⟩

theorem actual_configuration_line_slices
    (F : ActualPhysicalConfigApprox N d H) (i : I) :
    ∃ ns : ℕ→ℕ,StrictMono ns ∧ ∀ᵐ q ∂(volume : Measure Q),
      MemLp (fun t=>F.value (actualConfigurationLineSplit i (q,t))) 2 ∧
      MemLp (fun t=>F.jet i (actualConfigurationLineSplit i (q,t))) 2 ∧
      (∀ k,MemLp (fun t=>F.approx (ns k) (actualConfigurationLineSplit i (q,t))) 2) ∧
      (∀ k,MemLp (fun t=>F.approxJet (ns k) i (actualConfigurationLineSplit i (q,t))) 2) ∧
      Tendsto (fun k=>∫ t,‖F.approx (ns k) (actualConfigurationLineSplit i (q,t))-
        F.value (actualConfigurationLineSplit i (q,t))‖^2) atTop (𝓝 0) ∧
      Tendsto (fun k=>∫ t,‖F.approxJet (ns k) i (actualConfigurationLineSplit i (q,t))-
        F.jet i (actualConfigurationLineSplit i (q,t))‖^2) atTop (𝓝 0) := by
  let e := actualConfigurationLineSplit i
  have hMP := actual_configuration_line_split_measure i
  have hFM (k) : MemLp (F.approx k) 2 := (F.approxContinuous k).memLp_of_hasCompactSupport (F.approxCompact k)
  have hDM (k) : MemLp (F.approxJet k i) 2 := (F.approxJetContinuous k i).memLp_of_hasCompactSupport (F.approxJetCompact k i)
  have hS : Tendsto (fun k=>∫ p,‖F.approx k (e p)-F.value (e p)‖^2
      ∂(volume : Measure Q).prod (volume : Measure ℝ)) atTop (𝓝 0) := by
    apply F.approxStrong.congr'
    filter_upwards [] with k
    exact (hMP.integral_comp e.measurableEmbedding (fun x=>‖F.approx k x-F.value x‖^2)).symm
  have hSd : Tendsto (fun k=>∫ p,‖F.approxJet k i (e p)-F.jet i (e p)‖^2
      ∂(volume : Measure Q).prod (volume : Measure ℝ)) atTop (𝓝 0) := by
    apply (F.approxJetStrong i).congr'
    filter_upwards [] with k
    exact (hMP.integral_comp e.measurableEmbedding (fun x=>‖F.approxJet k i x-F.jet i x‖^2)).symm
  exact actual_product_strong_two_jet_slice_subsequence (volume : Measure Q) (volume : Measure ℝ)
    (fun k p=>F.approx k (e p)) (fun k p=>F.approxJet k i (e p)) (fun p=>F.value (e p)) (fun p=>F.jet i (e p))
    (fun k=>(hFM k).comp_measurePreserving hMP) (fun k=>(hDM k).comp_measurePreserving hMP)
    (F.valueMem.comp_measurePreserving hMP) ((F.jetMem i).comp_measurePreserving hMP) hS hSd

theorem actual_configuration_Hilbert_jet_locality (F : ActualPhysicalConfigApprox N d H) (i : I) :
    ∀ᵐ x ∂volume,F.value x=0→F.jet i x=0 := by
  let e := actualConfigurationLineSplit i
  have hMP := actual_configuration_line_split_measure i
  obtain ⟨ns,hns,hAE⟩ := actual_configuration_line_slices F i
  have hSide : ∀ᵐ q ∂(volume : Measure Q),∀ᵐ t ∂volume,F.value (e (q,t))=0→F.jet i (e (q,t))=0 := by
    filter_upwards [hAE] with q hq
    obtain ⟨hu,hw,hF,hD,hS,hSd⟩ := hq
    have hDer (k t) : HasDerivAt (fun s=>F.approx (ns k) (e (q,s))) (F.approxJet (ns k) i (e (q,t))) t := by
      simp only [e,actual_configuration_line_split_apply]
      exact F.approxDerivative (ns k) i q.1 q.2 t
    exact actual_Hilbert_Sobolev_approximation_locality_general _ _ _ _ hF hu hD hw hDer hS hSd
  let a (p : Q×ℝ) := ‖F.value (e p)‖
  let b (p : Q×ℝ) := ‖F.jet i (e p)‖
  have ha : AEMeasurable a ((volume : Measure Q).prod (volume : Measure ℝ)) :=
    (F.valueMem.aestronglyMeasurable.norm.comp_quasiMeasurePreserving hMP.quasiMeasurePreserving).aemeasurable
  have hb : AEMeasurable b ((volume : Measure Q).prod (volume : Measure ℝ)) :=
    ((F.jetMem i).aestronglyMeasurable.norm.comp_quasiMeasurePreserving hMP.quasiMeasurePreserving).aemeasurable
  have hNorm : ∀ᵐ q ∂volume,∀ᵐ t ∂volume,a (q,t)=0→b (q,t)=0 := by simpa only [a,b,norm_eq_zero] using hSide
  have h := (hMP.symm e).quasiMeasurePreserving.ae
    (actual_ae_product_zero_implication (volume : Measure Q) (volume : Measure ℝ) a b ha hb hNorm)
  simpa only [a,b,e.apply_symm_apply,norm_eq_zero] using h

theorem actual_configuration_Hilbert_norm_weak_graph (F : ActualPhysicalConfigApprox N d H) :
    ActualConfigurationScalarPair volume (fun φ : ActualScalarSmoothTest X=>φ.value)
      (fun i φ x=>fderiv ℝ φ.value x (actualParticleCoordinateDirection i.1 i.2)) F.root F.rootJet := by
  intro i φ
  let e := actualConfigurationLineSplit i
  let g (x : X) := φ.value x
  let dg (x : X) := fderiv ℝ φ.value x (actualParticleCoordinateDirection i.1 i.2)
  let u (p : Q×ℝ) := F.value (e p)
  let w (p : Q×ℝ) := F.jet i (e p)
  let g' := g ∘ e
  let dg' := dg ∘ e
  let μ := (volume : Measure Q).prod (volume : Measure ℝ)
  have hMP := actual_configuration_line_split_measure i
  have hCg := φ.smooth.continuous.comp (actual_configuration_line_split_continuous i)
  have hCdg : Continuous dg' := ((φ.smooth.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)).comp
    (actual_configuration_line_split_continuous i)
  have hK := actual_coordinate_pullback_hasCompactSupport e (actual_configuration_line_split_symm_continuous i) g φ.compact
  have hKd := actual_coordinate_pullback_hasCompactSupport e (actual_configuration_line_split_symm_continuous i) dg
    (φ.compact.fderiv_apply ℝ (actualParticleCoordinateDirection i.1 i.2))
  have hG : MemLp g' 2 μ := hCg.memLp_of_hasCompactSupport hK
  have hDG : MemLp dg' 2 μ := hCdg.memLp_of_hasCompactSupport hKd
  obtain ⟨hRoot,hRJet⟩ := actual_configuration_norm_memLp F
  have hR : MemLp (fun p=>‖u p‖) 2 μ := hRoot.comp_measurePreserving hMP
  have hRJ : MemLp (fun p=>inner ℝ (actualHilbertDirection (u p)) (w p)) 2 μ :=
    (hRJet i).comp_measurePreserving hMP
  have hI1 : Integrable (fun p=>dg' p*‖u p‖) μ := hDG.integrable_mul hR
  have hI2 : Integrable (fun p=>g' p*inner ℝ (actualHilbertDirection (u p)) (w p)) μ := hG.integrable_mul hRJ
  obtain ⟨ns,hns,hAE⟩ := actual_configuration_line_slices F i
  have hPair : ∀ᵐ q ∂(volume : Measure Q),
      (∫ t,dg' (q,t)*‖u (q,t)‖)+(∫ t,g' (q,t)*inner ℝ (actualHilbertDirection (u (q,t))) (w (q,t)))=0 := by
    filter_upwards [hAE] with q hq
    obtain ⟨hu,hw,hF,hD,hS,hSd⟩ := hq
    have hDer (k t) : HasDerivAt (fun s=>F.approx (ns k) (e (q,s))) (F.approxJet (ns k) i (e (q,t))) t := by
      simp only [e,actual_configuration_line_split_apply]
      exact F.approxDerivative (ns k) i q.1 q.2 t
    have hφDer (t) : HasDerivAt (fun s=>g' (q,s)) (dg' (q,t)) t := by
      simp only [g',dg',g,dg,Function.comp_apply,e,actual_configuration_line_split_apply]
      exact actual_particle_smooth_test_line_derivative i.1 i.2 φ q.1 q.2 t
    have hKgs := actual_compact_product_field_slice g' hK q
    have hKdgs := actual_compact_product_field_slice dg' hKd q
    exact actual_Hilbert_Sobolev_norm_weak_pair _ _ _ _ hF hu hD hw hDer hS hSd _ _ hφDer
      ((hCg.comp (Continuous.prodMk_right q)).memLp_of_hasCompactSupport hKgs)
      ((hCdg.comp (Continuous.prodMk_right q)).memLp_of_hasCompactSupport hKdgs) hKgs hKdgs
  have h : (∫ p,dg' p*‖u p‖ ∂μ)+(∫ p,g' p*inner ℝ (actualHilbertDirection (u p)) (w p) ∂μ)=0 := by
    rw [integral_prod _ hI1,integral_prod _ hI2,←integral_add hI1.integral_prod_left hI2.integral_prod_left]
    exact (integral_congr_ae hPair).trans (integral_zero _ _)
  change (∫ p,dg (e p)*F.root (e p) ∂μ)+(∫ p,g (e p)*F.rootJet i (e p) ∂μ)=0 at h
  rw [hMP.integral_comp e.measurableEmbedding (fun x=>dg x*F.root x),
    hMP.integral_comp e.measurableEmbedding (fun x=>g x*F.rootJet i x)] at h
  exact h

#print axioms actual_configuration_norm_memLp
#print axioms actual_configuration_line_slices
#print axioms actual_configuration_Hilbert_jet_locality
#print axioms actual_configuration_Hilbert_norm_weak_graph
end LiebFiniteSpinSewing
