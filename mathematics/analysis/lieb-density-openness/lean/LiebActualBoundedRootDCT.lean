import LiebActualGenericRootCoefficientLimit

/-! Strong L² limit of nonnegative root values bounded by the same
actual square-integrable target root. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem actual_nonnegative_bounded_root_DCT (B : ℕ→X→ℝ) (b s : X→ℝ)
    (hB : ∀ n,AEStronglyMeasurable (B n) μ) (hb : AEStronglyMeasurable b μ)
    (hs : Integrable (fun x=>(s x)^2) μ)
    (hB0 : ∀ n x,0≤B n x ∧ B n x≤s x) (hb0 : ∀ x,0≤b x ∧ b x≤s x)
    (hP : ∀ x,Tendsto (fun n=>B n x) atTop (𝓝 (b x))) :
    Tendsto (fun n=>∫ x,(B n x-b x)^2 ∂μ) atTop (𝓝 0) := by
  have hm n : AEStronglyMeasurable (fun x=>(B n x-b x)^2) μ := ((hB n).sub hb).pow 2
  have hbd n : ∀ᵐ x ∂μ,‖(B n x-b x)^2‖≤(s x)^2 := by
    filter_upwards [] with x
    have h : |B n x-b x|≤s x := abs_le.mpr ⟨by linarith only [(hB0 n x).1,(hb0 x).2],by linarith only [(hB0 n x).2,(hb0 x).1]⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ((hb0 x).1.trans (hb0 x).2)).mpr h
  have hl : ∀ᵐ x ∂μ,Tendsto (fun n=>(B n x-b x)^2) atTop (𝓝 0) := by
    filter_upwards [] with x
    simpa only [sub_self,zero_pow (by norm_num : (2:ℕ)≠0)] using ((hP x).sub (tendsto_const_nhds (x:=b x))).pow 2
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun x=>(s x)^2) hm hs hbd hl
#print axioms actual_nonnegative_bounded_root_DCT
end LiebFiniteSpinSewing
