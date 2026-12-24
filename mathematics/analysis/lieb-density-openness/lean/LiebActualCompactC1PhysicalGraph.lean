import LiebActualComplexFullMarginalStrongH1

/-! Literal compact C1 physical coordinate fields satisfy the actual
C∞-test weak graph. This is the concrete starting point for products
of the Harriman phase and compact-smooth orbital approximants, and
later for finite tensor/determinant products. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {n : ℕ}
local notation "E" => (Fin (n+1)→ℝ)
local notation "Z" => (Fin n→ℝ)

theorem actual_compact_C1_real_coordinate_weak
    (j : Fin (n+1)) (a b φ ψ : E→ℝ)
    (ha : Continuous a) (hb : Continuous b) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hKa : HasCompactSupport a) (hKb : HasCompactSupport b) (hKφ : HasCompactSupport φ) (hKψ : HasCompactSupport ψ)
    (hDa : ∀ z t,HasDerivAt (fun s=>a (j.insertNth s z)) (b (j.insertNth t z)) t)
    (hDφ : ∀ z t,HasDerivAt (fun s=>φ (j.insertNth s z)) (ψ (j.insertNth t z)) t) :
    (∫ x,ψ x*a x)+(∫ x,φ x*b x)=0 := by
  let e := actualRetainedCoordinateSplit j
  let a' := a ∘ e
  let b' := b ∘ e
  let φ' := φ ∘ e
  let ψ' := ψ ∘ e
  have hC := actualRetainedCoordinateSplit_continuous j
  have hC' := actualRetainedCoordinateSplit_symm_continuous j
  have hA := ha.comp hC
  have hB := hb.comp hC
  have hP := hφ.comp hC
  have hQ := hψ.comp hC
  have hKA := actual_coordinate_pullback_hasCompactSupport e hC' a hKa
  have hKB := actual_coordinate_pullback_hasCompactSupport e hC' b hKb
  have hKP := actual_coordinate_pullback_hasCompactSupport e hC' φ hKφ
  have hKQ := actual_coordinate_pullback_hasCompactSupport e hC' ψ hKψ
  have hAM : MemLp a' 2 ((volume : Measure Z).prod (volume : Measure ℝ)) := hA.memLp_of_hasCompactSupport hKA
  have hBM : MemLp b' 2 ((volume : Measure Z).prod (volume : Measure ℝ)) := hB.memLp_of_hasCompactSupport hKB
  have hPM : MemLp φ' 2 ((volume : Measure Z).prod (volume : Measure ℝ)) := hP.memLp_of_hasCompactSupport hKP
  have hQM : MemLp ψ' 2 ((volume : Measure Z).prod (volume : Measure ℝ)) := hQ.memLp_of_hasCompactSupport hKQ
  have hI1 : Integrable (fun p=>ψ' p*a' p) ((volume : Measure Z).prod (volume : Measure ℝ)) := hQM.integrable_mul hAM
  have hI2 : Integrable (fun p=>φ' p*b' p) ((volume : Measure Z).prod (volume : Measure ℝ)) := hPM.integrable_mul hBM
  have hPair (z : Z) : (∫ t,ψ' (z,t)*a' (z,t))+(∫ t,φ' (z,t)*b' (z,t))=0 := by
    have hCz := Continuous.prodMk_right (Y:=ℝ) z
    have hKas := actual_compact_product_field_slice a' hKA z
    have hKbs := actual_compact_product_field_slice b' hKB z
    have hKps := actual_compact_product_field_slice φ' hKP z
    have hKqs := actual_compact_product_field_slice ψ' hKQ z
    have hDas (t) : HasDerivAt (fun s=>a' (z,s)) (b' (z,t)) t := by
      simp only [a',b',Function.comp_apply,e,actualRetainedCoordinateSplit_apply]; exact hDa z t
    have hDps (t) : HasDerivAt (fun s=>φ' (z,s)) (ψ' (z,t)) t := by
      simp only [φ',ψ',Function.comp_apply,e,actualRetainedCoordinateSplit_apply]; exact hDφ z t
    exact actual_smooth_real_line_weak_pair _ _ _ _ hDas hDps
      ((hA.comp hCz).memLp_of_hasCompactSupport hKas) ((hB.comp hCz).memLp_of_hasCompactSupport hKbs)
      ((hP.comp hCz).memLp_of_hasCompactSupport hKps) ((hQ.comp hCz).memLp_of_hasCompactSupport hKqs) hKps hKqs
  have h : (∫ p,ψ' p*a' p ∂(volume : Measure Z).prod (volume : Measure ℝ))+
      (∫ p,φ' p*b' p ∂(volume : Measure Z).prod (volume : Measure ℝ))=0 := by
    rw [integral_prod _ hI1,integral_prod _ hI2,←integral_add hI1.integral_prod_left hI2.integral_prod_left]
    exact (integral_congr_ae (ae_of_all _ hPair)).trans (integral_zero _ _)
  have hMP := actualRetainedCoordinateSplit_measure j
  change (∫ p,ψ (e p)*a (e p) ∂(volume : Measure Z).prod (volume : Measure ℝ))+
      (∫ p,φ (e p)*b (e p) ∂(volume : Measure Z).prod (volume : Measure ℝ))=0 at h
  rw [hMP.integral_comp e.measurableEmbedding (fun x=>ψ x*a x),
    hMP.integral_comp e.measurableEmbedding (fun x=>φ x*b x)] at h
  exact h

theorem actual_compact_C1_real_weak_graph
    (a : E→ℝ) (b : Fin (n+1)→E→ℝ)
    (ha : Continuous a) (hb : ∀ j,Continuous (b j)) (hKa : HasCompactSupport a)
    (hKb : ∀ j,HasCompactSupport (b j))
    (hDa : ∀ j z t,HasDerivAt (fun s=>a (j.insertNth s z)) (b j (j.insertNth t z)) t) :
    ActualScalarWeakPair volume (fun φ : ActualScalarSmoothTest E=>φ.value)
      (fun j φ x=>fderiv ℝ φ.value x (Pi.single (M:=fun _ : Fin (n+1)=>ℝ) j 1)) a b := by
  intro j φ
  let e : E := Pi.single j 1
  exact actual_compact_C1_real_coordinate_weak j a (b j) φ.value (fun x=>fderiv ℝ φ.value x e)
    ha (hb j) φ.smooth.continuous
    ((φ.smooth.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const))
    hKa (hKb j) φ.compact (φ.compact.fderiv_apply ℝ e) (hDa j) (actual_retained_smooth_test_line_derivative j φ)

#print axioms actual_compact_C1_real_coordinate_weak
#print axioms actual_compact_C1_real_weak_graph
end LiebFiniteSpinSewing

