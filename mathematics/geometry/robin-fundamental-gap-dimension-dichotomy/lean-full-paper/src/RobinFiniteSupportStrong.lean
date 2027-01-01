import RobinVariableMulStrong
import RobinWeakStrongInner
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1200000
variable {X:Type*} [MeasurableSpace X]
theorem finite_support_strong (μ:Measure X) {S:Set X} (hS:MeasurableSet S) (hfin:μ S<∞)
    (f:ℕ→Lp ℝ 2 μ) (v:Lp ℝ 2 μ) {C:ℝ} (hC:0≤C)
    (hF:∀ n,∀ᵐ z ∂μ,|f n z|≤C) (hV:∀ᵐ z ∂μ,|v z|≤C)
    (hFS:∀ n,∀ᵐ z ∂μ,z∉S→f n z=0) (hVS:∀ᵐ z ∂μ,z∉S→v z=0)
    (h:∀ᵐ z ∂μ,Tendsto (fun n=>f n z) atTop (𝓝 (v z))) : Tendsto f atTop (𝓝 v) := by
  letI:IsFiniteMeasure (μ.restrict S):=⟨by rw [Measure.restrict_apply_univ];exact hfin⟩
  have h1:MemLp (S.indicator (fun _=> (1:ℝ))) 2 μ:=(memLp_indicator_iff_restrict hS).2 (memLp_const 1)
  let w:=h1.toLp _
  have hW:∀ᵐ z ∂μ,w z=S.indicator (fun _=> (1:ℝ)) z:=h1.coeFn_toLp
  have H:=robin_mul_Lp_tendsto μ (fun n z=>f n z) (fun z=>v z) (fun n=>Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    C hC hF hV h w
  have hA (n:ℕ):robinMulLp μ (fun z=>f n z) (Lp.aestronglyMeasurable _) C hC (hF n) w=f n:=by
    apply Lp.ext
    filter_upwards [robin_mul_ae μ (fun z=>f n z) (Lp.aestronglyMeasurable _) C hC (hF n) w,hW,hFS n] with z hz hw hs
    rw [hz,hw]
    by_cases hZ:z∈S
    · simp [hZ]
    · simp [hZ,hs hZ]
  have hB:robinMulLp μ (fun z=>v z) (Lp.aestronglyMeasurable _) C hC hV w=v:=by
    apply Lp.ext
    filter_upwards [robin_mul_ae μ (fun z=>v z) (Lp.aestronglyMeasurable _) C hC hV w,hW,hVS] with z hz hw hs
    rw [hz,hw]
    by_cases hZ:z∈S
    · simp [hZ]
    · simp [hZ,hs hZ]
  simpa only [hA,hB] using H
theorem finite_support_weight_memLp (μ:Measure X) {S:Set X} (hS:MeasurableSet S) (hfin:μ S<∞)
    {g:X→ℝ} (hg:AEStronglyMeasurable g μ) {C:ℝ}
    (hb:∀ᵐ z ∂μ,|g z|≤C) (hs:∀ᵐ z ∂μ,z∉S→g z=0) : MemLp g 2 μ := by
  letI:IsFiniteMeasure (μ.restrict S):=⟨by rw [Measure.restrict_apply_univ];exact hfin⟩
  have h1:MemLp (S.indicator (fun _=> C)) 2 μ:=(memLp_indicator_iff_restrict hS).2 (memLp_const C)
  apply h1.mono' hg
  filter_upwards [hb,hs] with z hz hz'
  rw [Real.norm_eq_abs]
  by_cases h:z∈S
  · simpa [h] using hz
  · simp [h,hz' h]
#print axioms finite_support_strong
#print axioms finite_support_weight_memLp
end RobinFull
