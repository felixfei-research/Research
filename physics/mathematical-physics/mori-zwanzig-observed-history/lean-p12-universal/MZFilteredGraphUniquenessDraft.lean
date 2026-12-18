import MZFilteredP12GraphEndpointDraft
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I

set_option maxHeartbeats 900000 in
theorem zero_integrated_graph_history_vanishes
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (h0 : ∀ v,U 0 v=v)
    (ρ : ℝ) (hρ : 0<ρ) (q : ℝ → H) (r : ℝ → E)
    (hq : Continuous q) (hq0 : q 0=0)
    (hr : ∀ t≥0, IntegrableOn r (Ioc 0 t) volume)
    (horth : ∀ t,J.toContinuousLinearMap.adjoint (q t)=0)
    (hgraph : ∀ t≥0, InGeneratorGraph U (primitive (fun s => q s+J (r s)) t)
        (q t+J ((ρ:ℂ) • primitive r t))) :
    ∀ t≥0, q t=0 ∧ primitive r t=0 := by
  let j : E →L[ℂ] H := J.toContinuousLinearMap
  let p : H →L[ℂ] E := j.adjoint
  let X := primitive q
  let R := primitive r
  have hX (t : ℝ) : HasDerivAt X (q t) t := continuous_primitive_deriv q hq t
  have hpX (t : ℝ) (ht : 0≤t) : p (X t)=0 := by
    unfold X primitive
    rw [←p.intervalIntegral_comp_comm (hq.intervalIntegrable 0 t)]
    simp only [show ∀ s, p (q s) = 0 from horth, intervalIntegral.integral_zero]
  have hE (t : ℝ) (ht : 0≤t) : (inner ℂ (X t) (q t)).re+ρ*‖R t‖^2≤0 := by
    have h := hgraph t ht
    rw [primitive_add_observed J t ht q r hq (hr t ht)] at h
    have hN := generatorGraph_dissipative U hc h0 h
    change (inner ℂ (X t+j (R t)) (q t+j ((ρ:ℂ) • R t))).re ≤0 at hN
    have he₁ : inner ℂ (j (R t)) (q t)=0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right,show p (q t)=0 from horth t,inner_zero_right]
    have he₂ : inner ℂ (X t) (j ((ρ:ℂ) • R t))=0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left,hpX t ht,inner_zero_left]
    rw [inner_add_left,inner_add_right,inner_add_right,he₁,he₂,add_zero,zero_add] at hN
    change (inner ℂ (X t) (q t)+inner ℂ (J (R t)) (J ((ρ:ℂ) • R t))).re≤0 at hN
    rw [J.inner_map_map,inner_smul_right,inner_self_eq_norm_sq_to_K,Complex.add_re] at hN
    have he : ((ρ:ℂ)*(‖R t‖:ℂ)^2).re=ρ*‖R t‖^2 := by simp [pow_two,Complex.mul_re]
    change (inner ℂ (X t) (q t)).re+((ρ:ℂ)*(‖R t‖:ℂ)^2).re≤0 at hN
    simpa only [he] using hN
  let e := fun t => ‖X t‖^2
  have he (t : ℝ) : HasDerivAt e (2*(inner ℂ (X t) (q t)).re) t := by
    letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
    simpa only [e,real_inner_eq_re_inner ℂ] using (hX t).norm_sq
  have hAnt : AntitoneOn e (Ici (0:ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t ht => (he t).continuousAt.continuousWithinAt)
      (fun t ht => (he t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(he t).deriv]
    have hi : 0≤t := interior_subset ht
    linarith [hE t hi,mul_nonneg hρ.le (sq_nonneg ‖R t‖)]
  have hX0 (t : ℝ) (ht : 0≤t) : X t=0 := by
    have hn := hAnt (a:=0) (b:=t) (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    have he0 : e 0=0 := by simp [e,X,primitive]
    rw [he0] at hn
    exact norm_eq_zero.mp (by nlinarith [show ‖X t‖^2≤0 from hn])
  intro t ht
  have htq : q t=0 := by
    rcases ht.lt_or_eq with ht' | rfl
    · have hE : X =ᶠ[𝓝 t] (fun _ => (0:H)) :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht' : ∀ᶠ y in 𝓝 t, y∈Ioi 0)
          (fun y hy => hX0 y hy.le)
      rw [← (hX t).deriv,hE.deriv_eq,deriv_const]
    · exact hq0
  refine ⟨htq,?_⟩
  have hN := hE t ht
  rw [hX0 t ht,inner_zero_left,Complex.zero_re,zero_add] at hN
  change R t=0
  apply norm_eq_zero.mp
  by_contra hh
  exact (not_lt_of_ge hN) (mul_pos hρ (sq_pos_of_ne_zero hh))

#print axioms zero_integrated_graph_history_vanishes
end MZResidue
