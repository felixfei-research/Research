import LiebActualParticleCartesianSplit

/-! Genuine weak derivatives on the entire Euclidean N-particle
configuration measure. A nested exact coordinate/particle split,
compact test functions and Fubini prove the compact-C1 start.
Strong L² closure gives the actual complex wavefunction weak graph. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Z" => (Fin N→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_compact_C1_configuration_coordinate_weak
    (i : Fin (N+1)) (j : Fin (d+1)) (a b φ ψ : X→ℝ)
    (ha : Continuous a) (hb : Continuous b) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hKa : HasCompactSupport a) (hKb : HasCompactSupport b) (hKφ : HasCompactSupport φ) (hKψ : HasCompactSupport ψ)
    (hDa : ∀ Y z t,HasDerivAt (fun s=>a (i.insertNth (j.insertNth s z) Y))
      (b (i.insertNth (j.insertNth t z) Y)) t)
    (hDφ : ∀ Y z t,HasDerivAt (fun s=>φ (i.insertNth (j.insertNth s z) Y))
      (ψ (i.insertNth (j.insertNth t z) Y)) t) :
    (∫ x,ψ x*a x)+(∫ x,φ x*b x)=0 := by
  let e := actualParticleSplit (d:=d) i
  let a' := a ∘ e
  let b' := b ∘ e
  let φ' := φ ∘ e
  let ψ' := ψ ∘ e
  have hC := actualParticleSplit_continuous (d:=d) i
  have hC' := actualParticleSplit_symm_continuous (d:=d) i
  have hA := ha.comp hC
  have hB := hb.comp hC
  have hP := hφ.comp hC
  have hQ := hψ.comp hC
  have hKA := actual_coordinate_pullback_hasCompactSupport e hC' a hKa
  have hKB := actual_coordinate_pullback_hasCompactSupport e hC' b hKb
  have hKP := actual_coordinate_pullback_hasCompactSupport e hC' φ hKφ
  have hKQ := actual_coordinate_pullback_hasCompactSupport e hC' ψ hKψ
  have hAM : MemLp a' 2 ((volume : Measure Z).prod (volume : Measure E)) := hA.memLp_of_hasCompactSupport hKA
  have hBM : MemLp b' 2 ((volume : Measure Z).prod (volume : Measure E)) := hB.memLp_of_hasCompactSupport hKB
  have hPM : MemLp φ' 2 ((volume : Measure Z).prod (volume : Measure E)) := hP.memLp_of_hasCompactSupport hKP
  have hQM : MemLp ψ' 2 ((volume : Measure Z).prod (volume : Measure E)) := hQ.memLp_of_hasCompactSupport hKQ
  have hI1 : Integrable (fun p=>ψ' p*a' p) ((volume : Measure Z).prod (volume : Measure E)) := hQM.integrable_mul hAM
  have hI2 : Integrable (fun p=>φ' p*b' p) ((volume : Measure Z).prod (volume : Measure E)) := hPM.integrable_mul hBM
  have hPair (Y : Z) : (∫ t,ψ' (Y,t)*a' (Y,t))+(∫ t,φ' (Y,t)*b' (Y,t))=0 := by
    have hCY := Continuous.prodMk_right (Y:=E) Y
    have hKas := actual_compact_product_field_slice a' hKA Y
    have hKbs := actual_compact_product_field_slice b' hKB Y
    have hKps := actual_compact_product_field_slice φ' hKP Y
    have hKqs := actual_compact_product_field_slice ψ' hKQ Y
    have hDas (z : Fin d→ℝ) (t : ℝ) : HasDerivAt (fun s=>a' (Y,j.insertNth s z)) (b' (Y,j.insertNth t z)) t := by
      simp only [a',b',Function.comp_apply,e,actualParticleSplit_apply]; exact hDa Y z t
    have hDps (z : Fin d→ℝ) (t : ℝ) : HasDerivAt (fun s=>φ' (Y,j.insertNth s z)) (ψ' (Y,j.insertNth t z)) t := by
      simp only [φ',ψ',Function.comp_apply,e,actualParticleSplit_apply]; exact hDφ Y z t
    exact actual_compact_C1_real_coordinate_weak j (fun t=>a' (Y,t)) (fun t=>b' (Y,t))
      (fun t=>φ' (Y,t)) (fun t=>ψ' (Y,t))
      (hA.comp hCY) (hB.comp hCY) (hP.comp hCY) (hQ.comp hCY)
      hKas hKbs hKps hKqs hDas hDps
  have h : (∫ p,ψ' p*a' p ∂(volume : Measure Z).prod (volume : Measure E))+
      (∫ p,φ' p*b' p ∂(volume : Measure Z).prod (volume : Measure E))=0 := by
    rw [integral_prod _ hI1,integral_prod _ hI2,←integral_add hI1.integral_prod_left hI2.integral_prod_left]
    exact (integral_congr_ae (ae_of_all _ hPair)).trans (integral_zero _ _)
  have hMP := actualParticleSplit_measure (d:=d) i
  change (∫ p,ψ (e p)*a (e p) ∂(volume : Measure Z).prod (volume : Measure E))+
      (∫ p,φ (e p)*b (e p) ∂(volume : Measure Z).prod (volume : Measure E))=0 at h
  rw [hMP.integral_comp e.measurableEmbedding (fun x=>ψ x*a x),
    hMP.integral_comp e.measurableEmbedding (fun x=>φ x*b x)] at h
  exact h

def ActualConfigurationScalarPair
    {Q T J : Type*} [MeasurableSpace Q] (μ : Measure Q)
    (g : T→Q→ℝ) (dg : J→T→Q→ℝ) (a : Q→ℝ) (b : J→Q→ℝ) : Prop :=
  ∀ i φ,(∫ x,dg i φ x*a x ∂μ)+(∫ x,g φ x*b i x ∂μ)=0

theorem actual_configuration_scalar_pair_strong_limit
    {Q T J : Type*} [MeasurableSpace Q] (μ : Measure Q)
    (g : T→Q→ℝ) (dg : J→T→Q→ℝ)
    (hg : ∀ φ,MemLp (g φ) 2 μ) (hdg : ∀ i φ,MemLp (dg i φ) 2 μ)
    (A : ℕ→Q→ℝ) (B : ℕ→J→Q→ℝ) (a : Q→ℝ) (b : J→Q→ℝ)
    (hA : ∀ k,MemLp (A k) 2 μ) (hB : ∀ k i,MemLp (B k i) 2 μ)
    (ha : MemLp a 2 μ) (hb : ∀ i,MemLp (b i) 2 μ)
    (hS : Tendsto (fun k=>∫ x,(A k x-a x)^2 ∂μ) atTop (𝓝 0))
    (hSd : ∀ i,Tendsto (fun k=>∫ x,(B k i x-b i x)^2 ∂μ) atTop (𝓝 0))
    (hWeak : ∀ k,ActualConfigurationScalarPair μ g dg (A k) (B k)) :
    ActualConfigurationScalarPair μ g dg a b := by
  intro i φ
  have h := actual_scalar_weak_pair_strong_limit (d:=1) μ g (fun _=>dg i) hg (fun _=>hdg i)
    A (fun k _=>B k i) a (fun _=>b i) hA (fun k _=>hB k i) ha (fun _=>hb i)
    hS (fun _=>hSd i) (fun k _ φ=>hWeak k i φ)
  exact h 0 φ

def ActualComplexConfigurationWeakGraph (a : X→ℂ) (b : I→X→ℂ) : Prop :=
  ActualConfigurationScalarPair volume (fun φ : ActualScalarSmoothTest X=>φ.value)
    (fun i φ x=>fderiv ℝ φ.value x (actualParticleCoordinateDirection i.1 i.2))
    (fun x=>(a x).re) (fun i x=>(b i x).re) ∧
  ActualConfigurationScalarPair volume (fun φ : ActualScalarSmoothTest X=>φ.value)
    (fun i φ x=>fderiv ℝ φ.value x (actualParticleCoordinateDirection i.1 i.2))
    (fun x=>(a x).im) (fun i x=>(b i x).im)

theorem actual_compact_C1_complex_configuration_weak_graph
    (a : X→ℂ) (b : I→X→ℂ)
    (ha : Continuous a) (hb : ∀ i,Continuous (b i)) (hKa : HasCompactSupport a)
    (hKb : ∀ i,HasCompactSupport (b i))
    (hDa : ∀ (i : I) Y z t,HasDerivAt (fun s=>a (i.1.insertNth (i.2.insertNth s z) Y))
      (b i (i.1.insertNth (i.2.insertNth t z) Y)) t) :
    ActualComplexConfigurationWeakGraph a b := by
  constructor
  · intro i φ
    let e := actualParticleCoordinateDirection i.1 i.2
    exact actual_compact_C1_configuration_coordinate_weak i.1 i.2 (fun x=>(a x).re) (fun x=>(b i x).re)
      φ.value (fun x=>fderiv ℝ φ.value x e)
      (Complex.continuous_re.comp ha) (Complex.continuous_re.comp (hb i)) φ.smooth.continuous
      ((φ.smooth.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const))
      (hKa.comp_left Complex.zero_re) ((hKb i).comp_left Complex.zero_re) φ.compact (φ.compact.fderiv_apply ℝ e)
      (fun Y z t=>Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hDa i Y z t))
      (actual_particle_smooth_test_line_derivative i.1 i.2 φ)
  · intro i φ
    let e := actualParticleCoordinateDirection i.1 i.2
    exact actual_compact_C1_configuration_coordinate_weak i.1 i.2 (fun x=>(a x).im) (fun x=>(b i x).im)
      φ.value (fun x=>fderiv ℝ φ.value x e)
      (Complex.continuous_im.comp ha) (Complex.continuous_im.comp (hb i)) φ.smooth.continuous
      ((φ.smooth.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const))
      (hKa.comp_left Complex.zero_im) ((hKb i).comp_left Complex.zero_im) φ.compact (φ.compact.fderiv_apply ℝ e)
      (fun Y z t=>Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hDa i Y z t))
      (actual_particle_smooth_test_line_derivative i.1 i.2 φ)

theorem actual_complex_configuration_graph_strong_limit
    (A : ℕ→X→ℂ) (B : ℕ→I→X→ℂ) (a : X→ℂ) (b : I→X→ℂ)
    (hA : ∀ k,MemLp (A k) 2) (hB : ∀ k i,MemLp (B k i) 2)
    (ha : MemLp a 2) (hb : ∀ i,MemLp (b i) 2)
    (hS : Tendsto (fun k=>∫ x,‖A k x-a x‖^2) atTop (𝓝 0))
    (hSd : ∀ i,Tendsto (fun k=>∫ x,‖B k i x-b i x‖^2) atTop (𝓝 0))
    (hWeak : ∀ k,ActualComplexConfigurationWeakGraph (A k) (B k)) :
    ActualComplexConfigurationWeakGraph a b := by
  have hVal := actual_complex_projection_L2_strong volume A a hA ha hS
  have hJet (i) := actual_complex_projection_L2_strong volume (fun k=>B k i) (b i) (fun k=>hB k i) (hb i) (hSd i)
  have hTv (φ : ActualScalarSmoothTest X) := actual_smooth_test_value_L2 volume φ
  have hTj (i : I) (φ : ActualScalarSmoothTest X) := actual_smooth_test_direction_L2 volume φ (actualParticleCoordinateDirection i.1 i.2)
  constructor
  · exact actual_configuration_scalar_pair_strong_limit volume _ _ hTv hTj
      (fun k x=>(A k x).re) (fun k i x=>(B k i x).re) (fun x=>(a x).re) (fun i x=>(b i x).re)
      (fun k=>(actual_complex_re_im_memLp volume (A k) (hA k)).1)
      (fun k i=>(actual_complex_re_im_memLp volume (B k i) (hB k i)).1)
      (actual_complex_re_im_memLp volume a ha).1 (fun i=>(actual_complex_re_im_memLp volume (b i) (hb i)).1)
      hVal.1 (fun i=>(hJet i).1) (fun k=>(hWeak k).1)
  · exact actual_configuration_scalar_pair_strong_limit volume _ _ hTv hTj
      (fun k x=>(A k x).im) (fun k i x=>(B k i x).im) (fun x=>(a x).im) (fun i x=>(b i x).im)
      (fun k=>(actual_complex_re_im_memLp volume (A k) (hA k)).2)
      (fun k i=>(actual_complex_re_im_memLp volume (B k i) (hB k i)).2)
      (actual_complex_re_im_memLp volume a ha).2 (fun i=>(actual_complex_re_im_memLp volume (b i) (hb i)).2)
      hVal.2 (fun i=>(hJet i).2) (fun k=>(hWeak k).2)

#print axioms actual_configuration_scalar_pair_strong_limit
#print axioms actual_compact_C1_configuration_coordinate_weak
#print axioms actual_compact_C1_complex_configuration_weak_graph
#print axioms actual_complex_configuration_graph_strong_limit
end LiebFiniteSpinSewing
