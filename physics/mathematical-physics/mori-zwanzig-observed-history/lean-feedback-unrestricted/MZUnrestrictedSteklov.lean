/- Generalization of published finite-feedback module MZFeedbackSteklovDraft.lean; see source receipts. -/
import MZFeedbackOriginalResolvent
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace MZFeedbackUnrestricted
open MZResidue
theorem continuous_primitive_deriv {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] (f : ℝ → A) (h : Continuous f) (t : ℝ) : HasDerivAt (MZRaw.prim f) (f t) t := MZRaw.prim_der h t
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def feedbackAverage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (h : ℝ) (f : ℝ → F) (t : ℝ) : F :=
  h⁻¹ • (MZRaw.prim f (t+h) - MZRaw.prim f t)

omit [CompleteSpace H] in
theorem generatorGraph_sub_smul (U : ℝ → H →L[ℂ] H)
    {x₁ x₂ y₁ y₂ : H} (h₁ : InGeneratorGraph U x₁ y₁)
    (h₂ : InGeneratorGraph U x₂ y₂) (c : ℝ) :
    InGeneratorGraph U (c • (x₁-x₂)) (c • (y₁-y₂)) := by
  unfold InGeneratorGraph at *
  convert (h₁.sub h₂).const_smul c using 1
  ext t
  change (U t) (c • (x₁-x₂)) = c • ((U t) x₁ - (U t) x₂)
  rw [ContinuousLinearMap.map_smul_of_tower, map_sub]

theorem feedbackAverage_deriv (q : ℝ → H) (hc : Continuous q) (h t : ℝ) :
    HasDerivAt (feedbackAverage h q) (h⁻¹ • (q (t+h)-q t)) t := by
  have he : HasDerivAt (fun x : ℝ => x+h) 1 t := (hasDerivAt_id t).add_const h
  have ha := (continuous_primitive_deriv q hc (t+h)).hasFDerivAt.comp_hasDerivAt t he
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_smul, Function.comp_def] at ha
  exact (ha.sub (continuous_primitive_deriv q hc t)).const_smul h⁻¹

set_option maxHeartbeats 1200000 in
theorem feedback_steklov_dissipation
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (h0 : ∀ v,U 0 v=v)
    (ρ h t : ℝ) (ht : 0≤t) (hh : 0≤h)
    (g : H) (q : ℝ → H) (r f : ℝ → E)
    (hqc : Continuous q) (horth : ∀ t, J.toContinuousLinearMap.adjoint (q t)=0)
    (hqi : LocallyIntegrable q volume)
    (hri : LocallyIntegrable r volume)
    (hfi : LocallyIntegrable f volume)
    (hvi : LocallyIntegrable (fun s => q s + J (r s)) volume)
    (hgraph : ∀ t≥0,
      InGeneratorGraph U (MZRaw.prim (fun s => q s + J (r s)) t)
        (q t - g + J ((ρ:ℂ) • MZRaw.prim r t - MZRaw.prim f t))) :
    HasDerivAt (fun x => ‖feedbackAverage h q x‖^2)
      (2 * (inner ℂ (feedbackAverage h q t) (h⁻¹ • (q (t+h)-q t))).re) t ∧
    (inner ℂ (feedbackAverage h q t) (h⁻¹ • (q (t+h)-q t))).re +
      ρ * ‖feedbackAverage h r t‖^2 ≤
      (inner ℂ (feedbackAverage h r t) (feedbackAverage h f t)).re := by
  let j : E →L[ℂ] H := J.toContinuousLinearMap
  let p := j.adjoint
  let qh := feedbackAverage h q t
  let rh := feedbackAverage h r t
  let fh := feedbackAverage h f t
  let dq := h⁻¹ • (q (t+h)-q t)
  have hpq (v : ℝ) : p (MZRaw.prim q v)=0 := by
    have hqi' : IntervalIntegrable q volume 0 v := hqc.intervalIntegrable 0 v
    have e := p.intervalIntegral_comp_comm hqi'
    change (∫ s in (0:ℝ)..v, p (q s)) = p (MZRaw.prim q v) at e
    rw [show (fun s => p (q s)) = fun _ => (0:E) by
      funext s; exact horth s] at e
    simpa using e.symm
  have hpQ : p qh=0 := by
    dsimp [qh,feedbackAverage]
    rw [ContinuousLinearMap.map_smul_of_tower,map_sub,hpq,hpq,sub_zero,smul_zero]
  have hpD : p dq=0 := by
    dsimp [dq]
    rw [ContinuousLinearMap.map_smul_of_tower,map_sub,horth,horth,sub_zero,smul_zero]
  have ha (v : ℝ) :
      MZRaw.prim (fun s => q s+J (r s)) v = MZRaw.prim q v+j (MZRaw.prim r v) := by
    change (∫ s in (0:ℝ)..v, q s+j (r s)) = (∫ s in (0:ℝ)..v, q s)+j (∫ s in (0:ℝ)..v, r s)
    have hi : IntervalIntegrable r volume 0 v := intervalIntegrable_iff.mpr
      ((hri.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
    rw [intervalIntegral.integral_add (hqc.intervalIntegrable 0 v)
      (intervalIntegrable_iff.mpr (j.integrable_comp (intervalIntegrable_iff.mp hi)))]
    rw [j.intervalIntegral_comp_comm hi]
  have hg := generatorGraph_sub_smul U (hgraph (t+h) (by linarith)) (hgraph t ht) h⁻¹
  rw [ha,ha] at hg
  have hX : h⁻¹ • ((MZRaw.prim q (t+h)+j (MZRaw.prim r (t+h)))-(MZRaw.prim q t+j (MZRaw.prim r t))) =
      qh+j rh := by
    dsimp [qh,rh,feedbackAverage]
    simp only [ContinuousLinearMap.map_smul_of_tower,map_sub,smul_sub,smul_add]
    abel
  have hY : h⁻¹ • ((q (t+h)-g+j ((ρ:ℂ) • MZRaw.prim r (t+h)-MZRaw.prim f (t+h)))-
      (q t-g+j ((ρ:ℂ) • MZRaw.prim r t-MZRaw.prim f t))) = dq+j ((ρ:ℂ) • rh-fh) := by
    dsimp [dq,rh,fh,feedbackAverage]
    simp only [ContinuousLinearMap.map_smul_of_tower,map_sub,smul_sub,smul_add,smul_comm (h⁻¹ : ℝ) (ρ : ℝ)]
    abel
  change InGeneratorGraph U _ (h⁻¹ • ((q (t+h)-g+j ((ρ:ℂ) • MZRaw.prim r (t+h)-MZRaw.prim f (t+h)))-(q t-g+j ((ρ:ℂ) • MZRaw.prim r t-MZRaw.prim f t)))) at hg
  rw [hX,hY] at hg
  letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  refine ⟨?_,?_⟩
  · have hd := (feedbackAverage_deriv q hqc h t).norm_sq
    simpa only [real_inner_eq_re_inner ℂ] using hd
  have hn := generatorGraph_dissipative U hc h0 hg
  have he₁ : inner ℂ (j rh) dq=0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right,hpD,inner_zero_right]
  have he₂ : inner ℂ qh (j ((ρ:ℂ) • rh-fh))=0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left,hpQ,inner_zero_left]
  rw [inner_add_left,inner_add_right,inner_add_right,he₁,he₂,add_zero,zero_add] at hn
  change (inner ℂ qh dq+inner ℂ (J rh) (J ((ρ:ℂ) • rh-fh))).re≤0 at hn
  rw [J.inner_map_map,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
      Complex.add_re,Complex.sub_re] at hn
  have hrr : ((ρ:ℂ)*(‖rh‖:ℂ)^2).re=ρ*‖rh‖^2 := by simp [pow_two,Complex.mul_re]
  change (inner ℂ qh dq).re+(((ρ:ℂ)*(‖rh‖:ℂ)^2).re-(inner ℂ rh fh).re)≤0 at hn
  rw [hrr] at hn
  linarith

#print axioms feedback_steklov_dissipation
end MZFeedbackUnrestricted
