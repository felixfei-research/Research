import KleinGordonGGSZStokesFormula

open Set Filter MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1600000

/-- Exact GGSZ weighted sine bound (3.12), stated in bilateral Fourier
coefficients with the actual factor 2i for each positive sine mode. -/
def GGSZWeightedSineBound (v : Wiener) (B : ℝ) : Prop :=
  (∀ n : ℤ,v (-n)= -v n) ∧
  Summable (fun n : ℕ+=>((n:ℕ):ℝ)^2*‖(2*Complex.I)*v ((n:ℕ):ℤ)‖) ∧
  (∑' n : ℕ+,((n:ℕ):ℝ)^2*‖(2*Complex.I)*v ((n:ℕ):ℤ)‖)≤B

theorem ggsz_weighted_bound_to_wiener (v : Wiener) (B : ℝ) (h : GGSZWeightedSineBound v B) :
    ‖v‖≤B := ggsz_weighted_sine_bound v h.1 h.2.1 B h.2.2

/-- Actual derivative pullback from original z=s x to the positive
physical-axis parameter, where s=±1. The equation retains its sign. -/
theorem ggsz_signed_axis_derivatives (P : ℂ→Wiener) (s x : ℂ)
    (ha : AnalyticAt ℂ P (s*x)) :
    let W := fun t:ℂ=>P (s*t)
    DifferentiableAt ℂ W x ∧ DifferentiableAt ℂ (deriv W) x ∧
    deriv W x=s • deriv P (s*x) ∧
    deriv (deriv W) x=s^2 • deriv (deriv P) (s*x) := by
  let W := fun t:ℂ=>P (s*t)
  have hm (t : ℂ) : HasDerivAt (fun t:ℂ=>s*t) s t := by simpa using (hasDerivAt_id t).const_mul s
  have hW : HasDerivAt W (s • deriv P (s*x)) x := ha.differentiableAt.hasDerivAt.scomp x (hm x)
  have hPev : ∀ᶠ t : ℂ in nhds x,AnalyticAt ℂ P (s*t) := by
    exact ((continuous_const.mul continuous_id).continuousAt.tendsto.eventually ha.eventually_analyticAt)
  have heq : (fun t=>s • deriv P (s*t))=ᶠ[nhds x] deriv W := by
    filter_upwards [hPev] with t ht
    exact (ht.differentiableAt.hasDerivAt.scomp t (hm t)).deriv.symm
  have hD := (ha.deriv.differentiableAt.hasDerivAt.scomp x (hm x)).const_smul s
  have hW2 : HasDerivAt (deriv W) (s^2 • deriv (deriv P) (s*x)) x := by
    have hh : HasDerivAt (fun t=>s • deriv P (s*t)) (s^2 • deriv (deriv P) (s*x)) x := by
      simpa only [smul_smul,pow_two] using hD
    exact hh.congr_of_eventuallyEq heq.symm
  exact ⟨hW.differentiableAt,hW2.differentiableAt,hW.deriv,hW2.deriv⟩

/-- Original external GGSZ analytic-sine solution with its stated
weighted Laurent bounds yields exactly our profile interface.
The original existence theorem itself is external, not formalized.
The original domain and derivative-domain hypotheses are used to
supply the analytic-at and weighted bounds along the signed real ray. -/
theorem ggsz_profile_of_original_input
    (d : ℕ→ℂ) (P : ℂ→Wiener) (e : ℂ) (θ κ R L : ℝ)
    (he : e=Complex.I ∨ e= -Complex.I) (hR : 1≤R) (hL : 0≤L)
    (hAnalyticU : e= -Complex.I→AnalyticOnNhd ℂ P (ggszUnstableDomain θ κ))
    (hAnalyticS : e=Complex.I→AnalyticOnNhd ℂ P (ggszStableDomain θ κ))
    (hAxis : ∀ x:ℝ,R<x→
      let z := -Complex.I*e*(x:ℂ)
      AnalyticAt ℂ P z ∧
      (∀ n : ℤ,deriv (deriv P) z n+((n:ℂ)^2-1)*P z n= -innerNonlinear d (P z) n) ∧
      GGSZWeightedSineBound (P z- (-(Complex.I*z⁻¹)) • leadWiener) (L/x^3) ∧
      GGSZWeightedSineBound (deriv P z-(Complex.I*(z^2)⁻¹) • leadWiener) (L/x^4) ∧
      (∀ n : ℤ,n%2≠1→P z n=0) ∧ (∀ n : ℤ,P z (-n)= -P z n)) :
    GGSZProfile d (fun r=>P (-Complex.I*r)) e (Real.tan θ) κ := by
  let s := -Complex.I*e
  have hs : s=1 ∨ s= -1 := by
    unfold s
    rcases he with rfl|rfl <;> simp [Complex.I_mul_I]
  have hs2 : s^2=1 := by rcases hs with h|h <;> simp [h]
  have hsN : ‖s‖=1 := by rcases hs with h|h <;> simp [h]
  have hsz : s≠0 := norm_ne_zero_iff.mp (by rw [hsN];norm_num)
  unfold GGSZProfile
  constructor
  · intro r hr
    have hdom := ggsz_bank_subset_original e θ κ he r hr
    have hP : AnalyticAt ℂ P (-Complex.I*r) := by
      rcases he with h|h
      · exact hAnalyticS h _ (hdom.2 h)
      · exact hAnalyticU h _ (hdom.1 h)
    exact hP.comp (analyticAt_const.mul analyticAt_id)
  refine ⟨R,L,hR,hL,?_⟩
  intro x hx
  have hx0 : 0<x := zero_lt_one.trans (hR.trans_lt hx)
  have hxc : (x:ℂ)≠0 := by exact_mod_cast hx0.ne'
  let z := s*(x:ℂ)
  let W := fun t:ℂ=>P (s*t)
  have hWeq : (fun t:ℂ=>P (-Complex.I*(e*t)))=W := funext (fun t=>by unfold W s;rw [mul_assoc])
  simp only [hWeq,←mul_assoc]
  have ha := hAxis x hx
  change AnalyticAt ℂ P z ∧ _ at ha
  obtain ⟨hWd,hWd2,hW1,hW2⟩ := ggsz_signed_axis_derivatives P s (x:ℂ) ha.1
  change DifferentiableAt ℂ W (x:ℂ) ∧ DifferentiableAt ℂ (deriv W) (x:ℂ) ∧ _
  refine ⟨hWd,hWd2,?_,?_,?_,ha.2.2.2.2.1,ha.2.2.2.2.2⟩
  · intro n
    rw [hW2,hs2,one_smul]
    exact ha.2.1 n
  · have hlead : -(Complex.I*z⁻¹)=e⁻¹*(x:ℂ)⁻¹ := by
      unfold z s
      rcases he with h|h <;> rw [h] <;> simp [Complex.I_mul_I,Complex.inv_I]
    change ‖P z-(e⁻¹*(x:ℂ)⁻¹) • leadWiener‖≤L/x^3
    rw [←hlead]
    exact ggsz_weighted_bound_to_wiener _ _ ha.2.2.1
  · have hlead : s*(Complex.I*(z^2)⁻¹)= -(e⁻¹*((x:ℂ)^2)⁻¹) := by
      unfold z s
      rcases he with h|h <;> rw [h] <;> simp [Complex.I_mul_I,Complex.inv_I]
    rw [hW1]
    change ‖s • deriv P z- (-(e⁻¹*((x:ℂ)^2)⁻¹)) • leadWiener‖≤L/x^4
    have hsml : (s*(Complex.I*(z^2)⁻¹)) • leadWiener=s • ((Complex.I*(z^2)⁻¹) • leadWiener) := (smul_smul _ _ _).symm
    rw [←hlead,hsml,←smul_sub,norm_smul,hsN,one_mul]
    exact ggsz_weighted_bound_to_wiener _ _ ha.2.2.2.1

end KGActual
#print axioms KGActual.ggsz_profile_of_original_input
