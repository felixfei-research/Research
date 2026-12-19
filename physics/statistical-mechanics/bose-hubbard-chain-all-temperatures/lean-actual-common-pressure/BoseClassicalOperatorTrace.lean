import BoseActualOpenPressure

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Real InnerProductSpace Topology Matrix Matrix.Norms.Operator
noncomputable section
namespace BoseTransfer
open Classical

/-- Classical block-diagonal compact-operator power limit on a countable
measurable orthogonal decomposition with one strictly separated radius.
No trace, chain, or pressure appears in the hypothesis or conclusion. -/
def ClassicalDiagonalBlockPower : Prop :=
  ∀ {A : Type} [MeasurableSpace A] (m : Measure A) [SigmaFinite m]
      (q : A → ℤ), Measurable q →
    ∀ (k : A×A → ℝ), Measurable k → (∀ᵐ z ∂m.prod m, q z.1 ≠ q z.2 → k z = 0) →
      ∀ K : HistL2 (m.prod m), (k =ᵐ[m.prod m] K) →
      ∀ B : ℤ → HistL2 (m.prod m),
      (∀ w, (fun z => if q z.1 = w ∧ q z.2 = w then k z else 0) =ᵐ[m.prod m] B w) →
      ∀ D : (w : ℤ) → PositiveKernelPerronData m {a | q a = w} (actualKernelTransfer m (B w)),
      (∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ w ≠ 0, (D w).r ≤ c*(D 0).r) →
      Tendsto (fun n : ℕ => (((D 0).r^n)⁻¹) • (actualKernelTransfer m K)^n)
        atTop (𝓝 (D 0).P)

def finiteCyclicPartition {A : Type*} [MeasurableSpace A] (m : Measure A)
    (k : A×A → ℝ≥0∞) {n : ℕ} (hn : 0 < n) : ℝ≥0∞ :=
  ∫⁻ H : Fin n → A, (∏ x, k (H ((cycleNeighborEquiv hn).symm x),H x))
    ∂(Measure.pi fun _ : Fin n => m)

structure GenericTraceOfKernelData {A : Type*} [MeasurableSpace A] (m : Measure A) [SigmaFinite m]
    (K : HistL2 (m.prod m)) (kr : A×A → ℝ≥0∞) where
  traceFunctional : (HistL2 m →L[ℝ] HistL2 m) →L[ℝ] ℝ
  integral_cycle : ∀ n : ℕ, ∀ hn : 3 ≤ n,
    finiteCyclicPartition m kr (by omega : 0 < n) =
      ENNReal.ofReal (traceFunctional ((actualKernelTransfer m K)^(n-2)))
  rank_one : ∀ (P : HistL2 m →L[ℝ] HistL2 m) (u v : HistL2 m),
     (∀ f, P f = ⟪f,u⟫_ℝ • v) →
      traceFunctional P = ⟪((actualKernelTransfer m K)^2) v,u⟫_ℝ

/-- Generic Hilbert–Schmidt cyclic trace integral and continuous trace-duality
pairing with the square of the integral operator. -/
def ClassicalTraceOfKernel : Prop :=
  ∀ {A : Type} [MeasurableSpace A] (m : Measure A) [SigmaFinite m]
    (K : HistL2 (m.prod m)) (kr : A×A → ℝ≥0∞),
    Measurable kr → (∀ᵐ z ∂m.prod m, kr z = ENNReal.ofReal (K z) ∧ 0 ≤ K z) →
    Nonempty (GenericTraceOfKernelData m K kr)

theorem sector_kernel_as_cut (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) (w : ℤ) :
    (fun z : BondHistory×BondHistory => if historyCharge z.1 = w ∧ historyCharge z.2 = w then
      realHistoryKernel β U μ J z else 0) =ᵐ[historyProduct] boseSectorKernelL2 β U μ J hβ hU hJ w := by
  filter_upwards [MemLp.coeFn_toLp (blockReal_memLp β U μ J hβ hU hJ w)] with z hz
  change boseSectorKernelL2 β U μ J hβ hU hJ w z = blockRealKernel β U μ J w z at hz
  rw [hz]
  unfold blockRealKernel blockRawKernel
  by_cases h : historyCharge z.1 = w ∧ historyCharge z.2 = w
  · rw [if_pos h,if_pos (show z.1 ∈ historySector w ∧ z.2 ∈ historySector w from h)]
    rfl
  · rw [if_neg h,if_neg (show ¬ (z.1 ∈ historySector w ∧ z.2 ∈ historySector w) from h)]
    rfl

theorem actual_bose_full_power_limit (classicalPerron : ClassicalPositiveKernelPerron)
    (diagonalPower : ClassicalDiagonalBlockPower) (traceComparison : BoseWinding.FiniteTraceComparison)
    {β U μ J : ℝ} (hβ : 0 < β) (hU : 0 < U) (hJ : 0 < J)
    {Zlim : ℕ → ℝ} {Nlim : ℤ → ℕ → ℝ} (openTrace : BoseWinding.OpenTraceData β U μ J Zlim Nlim) :
    let p := actualSectorPerron classicalPerron β U μ J hβ hU hJ 0
    Tendsto (fun n : ℕ => ((p.r^n)⁻¹) • (boseActualTransfer β U μ J hβ hU hJ.le)^n)
      atTop (𝓝 p.P) := by
  letI : SigmaFinite bondMeasure := bondMeasure_sigmaFinite
  let K := boseActualKernelL2 β U μ J hβ hU hJ.le
  let B := boseSectorKernelL2 β U μ J hβ hU hJ.le
  let D := actualSectorPerron classicalPerron β U μ J hβ hU hJ
  have hm := (infiniteBondKernel_measurable β U μ J).ennreal_toReal
  have hz : ∀ᵐ z ∂historyProduct, historyCharge z.1 ≠ historyCharge z.2 →
      realHistoryKernel β U μ J z = 0 := by
    filter_upwards with z hz
    simp [realHistoryKernel,infiniteBondKernel_off_charge β U μ J _ _ hz]
  obtain ⟨κ,hκ,hsep⟩ := actual_bose_uniform_winding classicalPerron traceComparison hβ hU hJ openTrace
  apply diagonalPower bondMeasure historyCharge historyCharge_measurable _ hm hz K
    (MemLp.coeFn_toLp (real_kernel_memLp (μ:=μ) hβ hU hJ.le)).symm B
    (sector_kernel_as_cut β U μ J hβ hU hJ.le) D
  refine ⟨Real.exp (-κ/2),(Real.exp_pos _).le,?_,hsep⟩
  exact Real.exp_lt_one_iff.mpr (by linarith)

#print axioms actual_bose_full_power_limit
end BoseTransfer
