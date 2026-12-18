import MZFilteredGraphSymbolsDraft

open MeasureTheory Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I

theorem ambient_laplace_norm_le (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    {z : ℂ} (hz : 0<z.re) (v : H) :
    ‖semigroupLaplace U z v‖≤‖v‖/z.re := by
  have hi := laplace_integrable U hU hc z hz v
  have hw := (integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0).const_mul ‖v‖
  unfold semigroupLaplace
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ t in Ioi (0:ℝ), ‖v‖ * Real.exp (-z.re*t) := by
      apply integral_mono_ae hi.norm hw
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul,Complex.norm_exp]
      simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hc t ht.le v) (Real.exp_nonneg _)
    _ = _ := by
      rw [integral_const_mul,integral_exp_mul_Ioi (a := -z.re) (by linarith)]
      simp [div_eq_mul_inv]

theorem ambient_laplace_basis_analytic (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    {z : ℂ} (hz : 0<z.re) (v : H) :
    AnalyticAt ℂ (fun w => semigroupLaplace U w v) z := by
  exact ambient_vector_laplace_analytic (fun t => U t v) ‖v‖ 0
    ((hU v).mono Ioi_subset_Ici_self) (norm_nonneg _)
    (fun t ht => by simpa using hc t ht.le v) z (by simpa using hz)

theorem ambient_laplace_finite_action_analytic (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    {B : ℂ → E} {z : ℂ} (hz : 0<z.re) (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun w => semigroupLaplace U w (J (B w))) z := by
  have hS : AnalyticAt ℂ (fun w => ∑ i : I, B w i • semigroupLaplace U w (J (e i))) z := by
    rw [← Finset.sum_fn]
    apply Finset.analyticAt_sum
    intro i _
    let L : E →L[ℂ] ℂ := EuclideanSpace.proj i
    have hL : AnalyticAt ℂ (L ∘ B) z := (L.analyticAt (B z)).comp (f:=B) hB
    exact hL.smul (ambient_laplace_basis_analytic U hU hc hz (J (e i)))
  refine hS.congr ?_
  filter_upwards [(Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds hz))]
    with w hw
  let L := actualResolventCLM U hU hc w hw
  change (∑ i : I, B w i • L (J (e i))) = L (J (B w))
  conv_rhs => rw [← e_expansion (B w),map_sum,map_sum]
  simp only [map_smul]

theorem ambient_laplace_symbol_decay (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    {B : ℂ → E} {b : ℝ} (hb : 0<b) {k : ℕ} (hB : SymbolDecay b k B) :
    SymbolDecay b k (fun z => semigroupLaplace U z (J (B z))) := by
  obtain ⟨ha,C,hC,h⟩ := hB
  refine ⟨fun z hz => ambient_laplace_finite_action_analytic U J hU hc (hb.trans_le hz) (ha z hz),
    C/b,by positivity,?_⟩
  intro z hz h1
  calc
    _ ≤ ‖J (B z)‖/z.re := ambient_laplace_norm_le U hU hc (hb.trans_le hz) _
    _ ≤ ‖B z‖/b := by rw [J.norm_map]; exact div_le_div_of_nonneg_left (norm_nonneg _) hb hz
    _ ≤ (C/‖z‖^k)/b := div_le_div_of_nonneg_right (h z hz h1) hb.le
    _ = _ := by ring

#print axioms ambient_laplace_symbol_decay
end MZResidue
