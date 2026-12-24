import LiebActualHilbertPhysicalFibreDerivative

/-! For the actual compact smooth approximating wavefunction fields,
derive the finite support, coordinate derivative bound and pointwise
Lp section membership; both value and derivative fibres are continuous. -/
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
variable (ν : Measure Y) [SFinite ν] [IsFiniteMeasureOnCompacts ν]

theorem actual_compact_Hilbert_wavefield_bound (f : ℝ×Y→V) (hC : Continuous f) (hK : HasCompactSupport f) :
    ∃ C≥0,∀ x,‖f x‖≤C := by
  obtain ⟨M,hM⟩ := (hK.isCompact.image hC).isBounded.exists_norm_le
  refine ⟨max M 0,le_max_right _ _,fun x=>?_⟩
  by_cases hx : x∈tsupport f
  · have h : ‖f x‖≤M := hM _ (mem_image_of_mem _ hx)
    exact h.trans (le_max_left M 0)
  · have he : f x=0 := by
      by_contra hn
      exact hx (subset_closure hn)
    simp [he]

theorem actual_compact_Hilbert_wavefield_fibre_support (f : ℝ×Y→V) (hK : HasCompactSupport f) :
    ∃ K : Set Y,IsCompact K ∧ ∀ t y,y∉K→f (t,y)=0 := by
  refine ⟨Prod.snd '' tsupport f,hK.isCompact.image continuous_snd,fun t y hy=>?_⟩
  by_contra hn
  exact hy ⟨(t,y),subset_closure hn,rfl⟩

theorem actual_Hilbert_wavefield_sections_memLp (f : ℝ×Y→V) (hC : Continuous f) (hK : HasCompactSupport f)
    (t : ℝ) : MemLp (fun y=>f (t,y)) 2 ν := by
  obtain ⟨K,hK',hSupport⟩ := actual_compact_Hilbert_wavefield_fibre_support f hK
  apply (hC.comp (Continuous.prodMk_right t)).memLp_of_hasCompactSupport
  apply hK'.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK'.isClosed
  intro y hy
  by_contra hn
  exact hy (hSupport t y hn)

theorem actual_compact_Hilbert_wavefield_fibre_continuous (f : ℝ×Y→V) (hC : Continuous f) (hK : HasCompactSupport f) :
    Continuous (actualHilbertFibreL2 ν f) := by
  obtain ⟨K,hK',hSupport⟩ := actual_compact_Hilbert_wavefield_fibre_support f hK
  obtain ⟨C,hC',hBound⟩ := actual_compact_Hilbert_wavefield_bound f hC hK
  have hMem := actual_Hilbert_wavefield_sections_memLp ν f hC hK
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  let P (s : ℝ) (y : Y) := ‖f (s,y)-f (t,y)‖^2
  let dom : Y→ℝ := K.indicator (fun _=>(2*C)^2)
  have hI : Integrable dom ν := (integrable_indicator_iff hK'.measurableSet).mpr
    (integrableOn_const hK'.measure_ne_top)
  have hMeas (s : ℝ) : AEStronglyMeasurable (P s) ν :=
    ((hMem s).aestronglyMeasurable.sub (hMem t).aestronglyMeasurable).norm.pow 2
  have hDom (s : ℝ) (y : Y) : ‖P s y‖≤dom y := by
    by_cases hy : y∈K
    · rw [show ‖P s y‖=P s y by exact Real.norm_of_nonneg (sq_nonneg _),show dom y=(2*C)^2 by simp [dom,hy]]
      have h := norm_sub_le (f (s,y)) (f (t,y))
      have h' : ‖f (s,y)-f (t,y)‖≤2*C := by linarith only [h,hBound (s,y),hBound (t,y)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤2*C)).mpr h'

    · simp [P,dom,hy,hSupport s y hy,hSupport t y hy]
  have hLim (y : Y) : Tendsto (fun s=>P s y) (𝓝 t) (𝓝 0) := by
    have h := (hC.comp (Continuous.prodMk_left y)).tendsto t
    simpa [P] using ((h.sub_const (f (t,y))).norm.pow 2)
  have h := tendsto_integral_filter_of_dominated_convergence dom (Eventually.of_forall hMeas)
    (Eventually.of_forall (fun s=>ae_of_all _ (hDom s))) hI (ae_of_all _ hLim)
  simp only [integral_zero] at h
  have hSq : Tendsto (fun s=>‖actualHilbertFibreL2 ν f s-actualHilbertFibreL2 ν f t‖^2) (𝓝 t) (𝓝 0) := by
    have hEq (s : ℝ) : ‖actualHilbertFibreL2 ν f s-actualHilbertFibreL2 ν f t‖^2=∫ y,P s y ∂ν := by
      simp only [actualHilbertFibreL2,dif_pos (hMem _)]
      simpa only [P] using actual_toLp_squared_difference ν
        (fun y=>f (s,y)) (fun y=>f (t,y)) (hMem s) (hMem t)
    simp_rw [hEq]
    exact h
  have hs := (Real.continuous_sqrt.tendsto 0).comp hSq
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using hs

theorem actual_compact_Hilbert_wavefield_fibre_derivative (f d : ℝ×Y→V)
    (hF : Continuous f) (hD : Continuous d) (hKf : HasCompactSupport f) (hKd : HasCompactSupport d)
    (hDer : ∀ t y,HasDerivAt (fun s=>f (s,y)) (d (t,y)) t) (t : ℝ) :
    HasDerivAt (actualHilbertFibreL2 ν f) (actualHilbertFibreL2 ν d t) t := by
  obtain ⟨Kf,hKf',hSf⟩ := actual_compact_Hilbert_wavefield_fibre_support f hKf
  obtain ⟨Kd,hKd',hSd⟩ := actual_compact_Hilbert_wavefield_fibre_support d hKd
  obtain ⟨C,hC,hBound⟩ := actual_compact_Hilbert_wavefield_bound d hD hKd
  let K := Kf∪Kd
  have hK : IsCompact K := hKf'.union hKd'
  exact actual_Hilbert_fibre_L2_hasDerivAt ν f d K hK.measurableSet hK.measure_ne_top C hC
    (actual_Hilbert_wavefield_sections_memLp ν f hF hKf) (actual_Hilbert_wavefield_sections_memLp ν d hD hKd) hDer
    (fun t y=>hBound (t,y)) (fun t y hy=>⟨hSf t y (fun h=>hy (Or.inl h)),hSd t y (fun h=>hy (Or.inr h))⟩) t

#print axioms actual_compact_Hilbert_wavefield_bound
#print axioms actual_compact_Hilbert_wavefield_fibre_support
#print axioms actual_Hilbert_wavefield_sections_memLp
#print axioms actual_compact_Hilbert_wavefield_fibre_continuous
#print axioms actual_compact_Hilbert_wavefield_fibre_derivative
end LiebFiniteSpinSewing

