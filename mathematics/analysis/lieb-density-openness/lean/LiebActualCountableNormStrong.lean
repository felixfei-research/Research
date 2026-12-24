import LiebActualCountableSquareIntegrability

/-! The actual countable norm and its literal real inner-product
gradient are strong L² limits of finite heads. Pointwise summability
and cross-series convergence follow from finite total component
energies; the finite-head gradient bounds give an integrable
dominating derivative square. -/
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal BigOperators
namespace LiebFiniteSpinSewing

def actualCountableRoot {Q : Type*} (v : ℕ→Q→ℝ) (x : Q) := Real.sqrt (∑' k,(v k x)^2)
def actualCountableRootJet {Q : Type*} (v w : ℕ→Q→ℝ) (x : Q) :=
  (∑' k,v k x*w k x)/actualCountableRoot v x
def actualFiniteHeadRoot {Q : Type*} (v : ℕ→Q→ℝ) (n : ℕ) (x : Q) :=
  Real.sqrt (∑ k∈Finset.range n,(v k x)^2)
def actualFiniteHeadRootJet {Q : Type*} (v w : ℕ→Q→ℝ) (n : ℕ) (x : Q) :=
  (∑ k∈Finset.range n,v k x*w k x)/actualFiniteHeadRoot v n x

theorem actual_countable_norm_and_jet_strong
    {Q : Type*} [MeasurableSpace Q] (μ : Measure Q) (v w : ℕ→Q→ℝ)
    (hvM : ∀ k,Measurable (v k)) (hwM : ∀ k,Measurable (w k))
    (hvI : ∀ k,Integrable (fun x=>(v k x)^2) μ)
    (hwI : ∀ k,Integrable (fun x=>(w k x)^2) μ)
    (hvS : Summable (fun k=>∫ x,(v k x)^2 ∂μ))
    (hwS : Summable (fun k=>∫ x,(w k x)^2 ∂μ)) :
    MemLp (actualCountableRoot v) 2 μ ∧ MemLp (actualCountableRootJet v w) 2 μ ∧
    (∀ n,MemLp (actualFiniteHeadRoot v n) 2 μ) ∧
    (∀ n,MemLp (actualFiniteHeadRootJet v w n) 2 μ) ∧
    Tendsto (fun n=>∫ x,(actualFiniteHeadRoot v n x-actualCountableRoot v x)^2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫ x,(actualFiniteHeadRootJet v w n x-actualCountableRootJet v w x)^2 ∂μ) atTop (𝓝 0) ∧
    (∫ x,(actualCountableRoot v x)^2 ∂μ)=∑' k,∫ x,(v k x)^2 ∂μ ∧
    (∫ x,(actualCountableRootJet v w x)^2 ∂μ)≤∑' k,∫ x,(w k x)^2 ∂μ := by
  let A (x : Q) := ∑' k,(v k x)^2
  let B (x : Q) := ∑' k,(w k x)^2
  let r := actualCountableRoot v
  let s := actualCountableRootJet v w
  let R := actualFiniteHeadRoot v
  let S := actualFiniteHeadRootJet v w
  obtain ⟨hvAe,hAI,hAE⟩ := actual_countable_square_summable_ae μ v hvI hvS
  obtain ⟨hwAe,hBI,hBE⟩ := actual_countable_square_summable_ae μ w hwI hwS
  have hAR (x) : (r x)^2=A x := Real.sq_sqrt (tsum_nonneg fun _=>sq_nonneg _)
  have hRlim : ∀ᵐ x ∂μ,Tendsto (fun n=>R n x) atTop (𝓝 (r x)) := by
    filter_upwards [hvAe] with x hx
    exact actual_countable_square_head_limit _ hx
  have hSlim : ∀ᵐ x ∂μ,Tendsto (fun n=>S n x) atTop (𝓝 (s x)) := by
    filter_upwards [hvAe,hwAe] with x hx hy
    exact actual_countable_cross_head_limit _ _ hx hy
  have hRM (n) : Measurable (R n) :=
    Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun k _=>(hvM k).pow_const 2)
  have hSM (n) : Measurable (S n) :=
    (Finset.measurable_sum _ fun k _=>(hvM k).mul (hwM k)).div (hRM n)
  have hrM := aestronglyMeasurable_of_tendsto_ae atTop (fun n=>(hRM n).aestronglyMeasurable) hRlim
  have hsM := aestronglyMeasurable_of_tendsto_ae atTop (fun n=>(hSM n).aestronglyMeasurable) hSlim
  have hrI : Integrable (fun x=>(r x)^2) μ := by simp_rw [hAR]; exact hAI
  have hRBound (n) : ∀ᵐ x ∂μ,(R n x)^2≤A x := by
    filter_upwards [hvAe] with x hx
    exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)).trans_le
      (hx.sum_le_tsum _ (fun k _=>sq_nonneg _))
  have hSBound (n) : ∀ᵐ x ∂μ,(S n x)^2≤B x := by
    filter_upwards [hwAe] with x hx
    exact actual_countable_cross_head_sq_bound _ _ hx n
  have hsB : ∀ᵐ x ∂μ,(s x)^2≤B x := by
    filter_upwards [hSlim,hwAe] with x hx hy
    exact le_of_tendsto (hx.pow 2) (Eventually.of_forall (fun n=>actual_countable_cross_head_sq_bound _ _ hy n))
  have hRI (n) : Integrable (fun x=>(R n x)^2) μ := hAI.mono' ((hRM n).pow_const 2).aestronglyMeasurable
    (by filter_upwards [hRBound n] with x hx; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (R n x))]; exact hx)
  have hSI (n) : Integrable (fun x=>(S n x)^2) μ := hBI.mono' ((hSM n).pow_const 2).aestronglyMeasurable
    (by filter_upwards [hSBound n] with x hx; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (S n x))]; exact hx)
  have hsI : Integrable (fun x=>(s x)^2) μ := hBI.mono' (hsM.pow 2)
    (by filter_upwards [hsB] with x hx; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (s x))]; exact hx)
  have hRS : Tendsto (fun n=>∫ x,(R n x-r x)^2 ∂μ) atTop (𝓝 0) := by
    have hD (n) : AEStronglyMeasurable (fun x=>(R n x-r x)^2) μ := ((hRM n).aestronglyMeasurable.sub hrM).pow 2
    have hBnd (n) : ∀ᵐ x ∂μ,‖(R n x-r x)^2‖≤4*A x := by
      filter_upwards [hRBound n] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have hr := hAR x
      nlinarith only [hx,hr,sq_nonneg (R n x+r x)]
    have hLim : ∀ᵐ x ∂μ,Tendsto (fun n=>(R n x-r x)^2) atTop (𝓝 (0:ℝ)) := by
      filter_upwards [hRlim] with x hx
      simpa using (hx.sub_const (r x)).pow 2
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun x=>4*A x) hD (hAI.const_mul _) hBnd hLim
  have hSS : Tendsto (fun n=>∫ x,(S n x-s x)^2 ∂μ) atTop (𝓝 0) := by
    have hD (n) : AEStronglyMeasurable (fun x=>(S n x-s x)^2) μ := ((hSM n).aestronglyMeasurable.sub hsM).pow 2
    have hBnd (n) : ∀ᵐ x ∂μ,‖(S n x-s x)^2‖≤4*B x := by
      filter_upwards [hSBound n,hsB] with x hx hy
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith only [hx,hy,sq_nonneg (S n x+s x)]
    have hLim : ∀ᵐ x ∂μ,Tendsto (fun n=>(S n x-s x)^2) atTop (𝓝 (0:ℝ)) := by
      filter_upwards [hSlim] with x hx
      simpa using (hx.sub_const (s x)).pow 2
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun x=>4*B x) hD (hBI.const_mul _) hBnd hLim
  refine ⟨(memLp_two_iff_integrable_sq hrM).mpr hrI,(memLp_two_iff_integrable_sq hsM).mpr hsI,
    fun n=>(memLp_two_iff_integrable_sq (hRM n).aestronglyMeasurable).mpr (hRI n),
    fun n=>(memLp_two_iff_integrable_sq (hSM n).aestronglyMeasurable).mpr (hSI n),
    hRS,hSS,?_,?_⟩
  · change (∫ x,(r x)^2 ∂μ)=_
    simp_rw [hAR]; exact hAE
  · exact (integral_mono_ae hsI hBI hsB).trans_eq hBE

#print axioms actual_countable_norm_and_jet_strong
end LiebFiniteSpinSewing
