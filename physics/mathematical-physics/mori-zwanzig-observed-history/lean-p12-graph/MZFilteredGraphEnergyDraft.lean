import MZFilteredRapidGraphDraft
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory Set
open scoped Topology
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I

theorem continuous_primitive_deriv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : ℝ → F) (h : Continuous f) (t : ℝ) :
    HasDerivAt (primitive f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem continuous_real_integral_deriv (f : ℝ → ℝ) (h : Continuous f) (t : ℝ) :
    HasDerivAt (fun u => ∫ x in (0:ℝ)..u, f x) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem actual_generatorGraph_path_deriv (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) {X Y : ℝ → H} (h : ∀ s,InGeneratorGraph U (X s) (Y s))
    {x y : H} {t : ℝ} (hx : HasDerivAt X x t) (hy : HasDerivAt Y y t) :
    InGeneratorGraph U x y := by
  let R := actualResolventCLM U hU hc 1 (by norm_num)
  let Rr := R.restrictScalars ℝ
  have hp (v w : H) : InGeneratorGraph U v w ↔ v=R (v-w) := by
    simpa only [R,one_smul] using generatorGraph_iff_resolvent U hU hc hu h0 1 (by norm_num) v w
  have he : X = fun s => Rr (X s-Y s) := funext fun s => (hp _ _).mp (h s)
  have hd := Rr.hasFDerivAt.comp_hasDerivAt t (hx.sub hy)
  rw [he] at hx
  exact (hp _ _).mpr (hx.unique hd)

set_option maxHeartbeats 1200000 in
theorem actual_smooth_graph_history_energy (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ : ℝ) (hρ : 0<ρ)
    (q : ℝ → H) (r f : ℝ → E)
    (hq : Differentiable ℝ q) (hr : Continuous r) (hf : Continuous f) (hq0 : q 0=0)
    (horth : ∀ t,J.toContinuousLinearMap.adjoint (q t)=0)
    (hgraph : ∀ t,
      InGeneratorGraph U (primitive (fun s => q s+J (r s)) t)
        (q t+J ((ρ:ℂ) • primitive r t-primitive f t))) (t : ℝ) (ht : 0≤t) :
    ‖q t‖^2+ρ*(∫ s in (0:ℝ)..t, ‖r s‖^2) ≤ ρ⁻¹*(∫ s in (0:ℝ)..t, ‖f s‖^2) := by
  let j : E →L[ℂ] H := J.toContinuousLinearMap
  let p : H →L[ℂ] E := j.adjoint
  let jr := j.restrictScalars ℝ
  let pr := p.restrictScalars ℝ
  have hJq (t : ℝ) : p (deriv q t)=0 := by
    have hd := pr.hasFDerivAt.comp_hasDerivAt t (hq t).hasDerivAt
    have he : pr ∘ q = fun _ => (0:E) := funext horth
    rw [he] at hd
    exact hd.unique (hasDerivAt_const t 0)
  have hqdiss (t : ℝ) :
      (inner ℂ (q t) (deriv q t)).re+ρ*‖r t‖^2 ≤ (inner ℂ (r t) (f t)).re := by
    have hx := continuous_primitive_deriv (fun s => q s+j (r s))
      (hq.continuous.add (j.continuous.comp hr)) t
    have hy := (hq t).hasDerivAt.add (jr.hasFDerivAt.comp_hasDerivAt t
      (((continuous_primitive_deriv r hr t).const_smul (ρ:ℂ)).sub (continuous_primitive_deriv f hf t)))
    have hd := actual_generatorGraph_path_deriv U hU hc hu h0 hgraph hx hy
    have hn := generatorGraph_dissipative U hc h0 hd
    change (inner ℂ (q t+j (r t)) (deriv q t+j ((ρ:ℂ) • r t-f t))).re ≤ 0 at hn
    have he₁ : inner ℂ (j (r t)) (deriv q t)=0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hJq,inner_zero_right]
    have he₂ : inner ℂ (q t) (j ((ρ:ℂ) • r t-f t))=0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left,show p (q t)=0 from horth t,inner_zero_left]
    rw [inner_add_left,inner_add_right,inner_add_right,he₁,he₂,add_zero,zero_add] at hn
    change (inner ℂ (q t) (deriv q t)+inner ℂ (J (r t)) (J ((ρ:ℂ) • r t-f t))).re≤0 at hn
    rw [J.inner_map_map,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
      Complex.add_re,Complex.sub_re] at hn
    have hrr : ((ρ:ℂ)*(‖r t‖:ℂ)^2).re=ρ*‖r t‖^2 := by simp [pow_two,Complex.mul_re]
    change (inner ℂ (q t) (deriv q t)).re+
      (((ρ:ℂ)*(‖r t‖:ℂ)^2).re-(inner ℂ (r t) (f t)).re)≤0 at hn
    rw [hrr] at hn
    linarith
  let T := fun s : ℝ =>
    ‖q s‖^2+ρ*(∫ x in (0:ℝ)..s, ‖r x‖^2) - ρ⁻¹*(∫ x in (0:ℝ)..s, ‖f x‖^2)
  have hT (s : ℝ) : HasDerivAt T
      (2*(inner ℂ (q s) (deriv q s)).re+ρ*‖r s‖^2-ρ⁻¹*‖f s‖^2) s := by
    letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
    have hq2 := HasDerivAt.norm_sq (hq s).hasDerivAt
    simp only [real_inner_eq_re_inner ℂ] at hq2
    exact (hq2.add ((continuous_real_integral_deriv (fun x => ‖r x‖^2) (hr.norm.pow 2) s).const_mul ρ)).sub
      ((continuous_real_integral_deriv (fun x => ‖f x‖^2) (hf.norm.pow 2) s).const_mul ρ⁻¹)
  have hTan : Antitone T := by
    apply antitone_of_deriv_nonpos (fun s => (hT s).differentiableAt)
    intro s
    rw [(hT s).deriv]
    have hi : (inner ℂ (r s) (f s)).re ≤ ‖r s‖*‖f s‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hYoung : 2*(‖r s‖*‖f s‖)≤ρ*‖r s‖^2+ρ⁻¹*‖f s‖^2 := by
      apply (le_of_mul_le_mul_left ?_ hρ)
      have hρ' : ρ*ρ⁻¹=1 := mul_inv_cancel₀ hρ.ne'
      nlinarith [sq_nonneg (ρ*‖r s‖-‖f s‖),show ρ*(ρ⁻¹*‖f s‖^2)=‖f s‖^2 by rw [← mul_assoc,hρ',one_mul]]
    linarith [hqdiss s]
  have he := hTan ht
  change T t≤T 0 at he
  simp only [T,hq0,norm_zero,zero_pow (by decide : (2:ℕ)≠0),intervalIntegral.integral_same,
    mul_zero,add_zero,sub_zero] at he
  exact sub_nonpos.mp he

#print axioms actual_smooth_graph_history_energy
end MZResidue
