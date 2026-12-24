import LiebActualCompactC1PhysicalGraph

/-! Complex orbital and determinant weak derivatives are represented
by the genuine real and imaginary physical weak graphs. Strong L²
complex value/jet convergence suffices by the bounded coordinate
projections, not an assumed complex Sobolev product rule. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {n : ℕ}
local notation "E" => (Fin (n+1)→ℝ)
def ActualComplexWeakGraph (a : E→ℂ) (b : Fin (n+1)→E→ℂ) : Prop :=
  ActualScalarWeakPair volume (fun φ : ActualScalarSmoothTest E=>φ.value)
    (fun j φ x=>fderiv ℝ φ.value x (Pi.single (M:=fun _ : Fin (n+1)=>ℝ) j 1))
    (fun x=>(a x).re) (fun j x=>(b j x).re) ∧
  ActualScalarWeakPair volume (fun φ : ActualScalarSmoothTest E=>φ.value)
    (fun j φ x=>fderiv ℝ φ.value x (Pi.single (M:=fun _ : Fin (n+1)=>ℝ) j 1))
    (fun x=>(a x).im) (fun j x=>(b j x).im)

theorem actual_compact_C1_complex_weak_graph
    (a : E→ℂ) (b : Fin (n+1)→E→ℂ)
    (ha : Continuous a) (hb : ∀ j,Continuous (b j)) (hKa : HasCompactSupport a)
    (hKb : ∀ j,HasCompactSupport (b j))
    (hDa : ∀ j z t,HasDerivAt (fun s=>a (j.insertNth s z)) (b j (j.insertNth t z)) t) :
    ActualComplexWeakGraph a b := by
  constructor
  · exact actual_compact_C1_real_weak_graph (fun x=>(a x).re) (fun j x=>(b j x).re)
      (Complex.continuous_re.comp ha) (fun j=>Complex.continuous_re.comp (hb j))
      (hKa.comp_left Complex.zero_re) (fun j=>(hKb j).comp_left Complex.zero_re)
      (fun j z t=>Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hDa j z t))
  · exact actual_compact_C1_real_weak_graph (fun x=>(a x).im) (fun j x=>(b j x).im)
      (Complex.continuous_im.comp ha) (fun j=>Complex.continuous_im.comp (hb j))
      (hKa.comp_left Complex.zero_im) (fun j=>(hKb j).comp_left Complex.zero_im)
      (fun j z t=>Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hDa j z t))

theorem actual_complex_re_im_memLp
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X→ℂ) (hf : MemLp f 2 μ) :
    MemLp (fun x=>(f x).re) 2 μ ∧ MemLp (fun x=>(f x).im) 2 μ := by
  exact ⟨hf.of_le (Complex.continuous_re.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ (fun x=>Complex.abs_re_le_norm _)),
    hf.of_le (Complex.continuous_im.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ (fun x=>Complex.abs_im_le_norm _))⟩

theorem actual_complex_projection_L2_strong
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (F : ℕ→X→ℂ) (f : X→ℂ)
    (hF : ∀ n,MemLp (F n) 2 μ) (hf : MemLp f 2 μ)
    (hS : Tendsto (fun n=>∫ x,‖F n x-f x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,((F n x).re-(f x).re)^2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫ x,((F n x).im-(f x).im)^2 ∂μ) atTop (𝓝 0) := by
  have hI (n) := (memLp_two_iff_integrable_sq_norm ((hF n).sub hf).aestronglyMeasurable).mp ((hF n).sub hf)
  have hRe (n) := ((actual_complex_re_im_memLp μ (F n) (hF n)).1.sub (actual_complex_re_im_memLp μ f hf).1)
  have hIm (n) := ((actual_complex_re_im_memLp μ (F n) (hF n)).2.sub (actual_complex_re_im_memLp μ f hf).2)
  have hR (n) : (∫ x,((F n x).re-(f x).re)^2 ∂μ)≤∫ x,‖F n x-f x‖^2 ∂μ := by
    apply integral_mono ((memLp_two_iff_integrable_sq (hRe n).aestronglyMeasurable).mp (hRe n)) (hI n)
    intro x
    change ((F n x).re-(f x).re)^2≤‖F n x-f x‖^2
    rw [←Complex.sub_re]
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_re_le_norm (F n x-f x))
  have hI' (n) : (∫ x,((F n x).im-(f x).im)^2 ∂μ)≤∫ x,‖F n x-f x‖^2 ∂μ := by
    apply integral_mono ((memLp_two_iff_integrable_sq (hIm n).aestronglyMeasurable).mp (hIm n)) (hI n)
    intro x
    change ((F n x).im-(f x).im)^2≤‖F n x-f x‖^2
    rw [←Complex.sub_im]
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_im_le_norm (F n x-f x))
  exact ⟨squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) hR hS,
    squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) hI' hS⟩

theorem actual_complex_weak_graph_strong_limit
    (A : ℕ→E→ℂ) (B : ℕ→Fin (n+1)→E→ℂ) (a : E→ℂ) (b : Fin (n+1)→E→ℂ)
    (hA : ∀ k,MemLp (A k) 2) (hB : ∀ k j,MemLp (B k j) 2)
    (ha : MemLp a 2) (hb : ∀ j,MemLp (b j) 2)
    (hS : Tendsto (fun k=>∫ x,‖A k x-a x‖^2) atTop (𝓝 0))
    (hSd : ∀ j,Tendsto (fun k=>∫ x,‖B k j x-b j x‖^2) atTop (𝓝 0))
    (hWeak : ∀ k,ActualComplexWeakGraph (A k) (B k)) :
    ActualComplexWeakGraph a b := by
  have hVal := actual_complex_projection_L2_strong volume A a hA ha hS
  have hJet (j) := actual_complex_projection_L2_strong volume (fun k=>B k j) (b j) (fun k=>hB k j) (hb j) (hSd j)
  have hTv (φ : ActualScalarSmoothTest E) := actual_smooth_test_value_L2 volume φ
  have hTj (j : Fin (n+1)) (φ : ActualScalarSmoothTest E) := actual_smooth_test_direction_L2 volume φ (Pi.single (M:=fun _ : Fin (n+1)=>ℝ) j 1)
  constructor
  · exact actual_scalar_weak_pair_strong_limit volume _ _ hTv hTj
      (fun k x=>(A k x).re) (fun k j x=>(B k j x).re) (fun x=>(a x).re) (fun j x=>(b j x).re)
      (fun k=>(actual_complex_re_im_memLp volume (A k) (hA k)).1)
      (fun k j=>(actual_complex_re_im_memLp volume (B k j) (hB k j)).1)
      (actual_complex_re_im_memLp volume a ha).1 (fun j=>(actual_complex_re_im_memLp volume (b j) (hb j)).1)
      hVal.1 (fun j=>(hJet j).1) (fun k=>(hWeak k).1)
  · exact actual_scalar_weak_pair_strong_limit volume _ _ hTv hTj
      (fun k x=>(A k x).im) (fun k j x=>(B k j x).im) (fun x=>(a x).im) (fun j x=>(b j x).im)
      (fun k=>(actual_complex_re_im_memLp volume (A k) (hA k)).2)
      (fun k j=>(actual_complex_re_im_memLp volume (B k j) (hB k j)).2)
      (actual_complex_re_im_memLp volume a ha).2 (fun j=>(actual_complex_re_im_memLp volume (b j) (hb j)).2)
      hVal.2 (fun j=>(hJet j).2) (fun k=>(hWeak k).2)

#print axioms actual_compact_C1_complex_weak_graph
#print axioms actual_complex_re_im_memLp
#print axioms actual_complex_projection_L2_strong
#print axioms actual_complex_weak_graph_strong_limit
end LiebFiniteSpinSewing

