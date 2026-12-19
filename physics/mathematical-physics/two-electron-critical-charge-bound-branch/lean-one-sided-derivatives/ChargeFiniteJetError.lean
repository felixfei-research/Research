import ChargeChartError
import ChargeJetPolynomial
open Set Metric Filter Topology Finset
open scoped NNReal
namespace CriticalChargeJets
variable {X H : Type*} [AddCommGroup X] [Module ℂ X]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [Nontrivial H]

noncomputable def physicalJetPolynomial (e : ℕ→ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (Quasimode.Λ (fun j => (e j:ℂ)) (x:ℂ) n).re

theorem physicalJetPolynomial_analytic (e : ℕ→ℝ) (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun z' => Quasimode.Λ (fun j => (e j:ℂ)) z' n) z := by
  unfold Quasimode.Λ
  fun_prop

theorem bound_branch_local_Cauchy (J A W : X→ₗ[ℂ] H) (u : ℕ→X) (e : ℕ→ℝ) (E : ℝ→ℝ)
    {a η M L₀ D₀ r : ℝ} (ha : 0<a) (hη : 0<η) (hM : 0≤M) (hL₀ : 0≤L₀)
    (hD₀ : 0≤D₀) (hr : 0<r)
    (hSmall : η*D₀*M≤1/2) (hProj : 2*a*L₀^2*D₀*M^2*η≤1/8)
    (hS : ∀ ε∈Ioo 0 r, ChargeSpectralFrame J A W (u 0) E ε a η M L₀ D₀)
    (hU : ‖J (u 0)‖≤1)
    (hA : A (u 0)=0)
    (hrec : ∀ j,A (u (j+1))+W (u j)=∑ k∈range (j+1),(e (k+1):ℂ) • J (u (j-k)))
    (n k : ℕ) (hk : k≤n) :
    ∃ C≥0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |iteratedDeriv k E ε-iteratedDeriv k (physicalJetPolynomial e n) ε| ≤ C*ε^(n+1-k) := by
  let b (j : ℕ) : ℂ := e j
  obtain ⟨B,hB,hR⟩ := complex_residual_fixed_order J A W u b n hA (fun j _ => hrec j)
  obtain ⟨K,hK,hQ⟩ := complex_quasimode_fixed_norm J u n
  have hη1 : 0<1+η := by positivity
  let C := (k.factorial:ℝ)*(8*B*(1+η)^(n+1))*η⁻¹^k
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  let d := min r ((16*(K+1)*(1+η))⁻¹)
  have hd : 0<d := lt_min hr (by positivity)
  have hI : Ioo (0:ℝ) d ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT hd
  filter_upwards [hI] with ε hε
  have he1 : 0<ε := hε.1
  let S := hS ε ⟨he1,hε.2.trans_le (min_le_left _ _)⟩
  let R : ℝ≥0 := ⟨η*ε,(mul_pos hη he1).le⟩
  have hRp : 0<R := NNReal.coe_pos.1 (mul_pos hη he1)
  let P := fun z : ℂ => Quasimode.Λ b z n
  have hN (z : ℂ) (hz : z∈closedBall (ε:ℂ) R) : ‖S.moment 0 z-S.base‖≤1/8 :=
    (S.close_to_real hz he1 ha.le hM hL₀ hD₀ hSmall).trans hProj
  have hAnalytic := S.value_analytic (fun z hz => (hN z hz).trans_lt (by norm_num))
  have hMatch := S.value_real_matches he1 hη (fun z hz => (hN z hz).trans_lt (by norm_num))
  have hLen : (1+η)*ε ≤ (16*(K+1))⁻¹ := by
    have h := hε.2.le.trans (min_le_right r _)
    exact ((mul_le_mul_of_nonneg_left h hη1.le)).trans_eq (by field_simp)
  have hLen1 : (1+η)*ε ≤ 1 := hLen.trans ((inv_le_one₀ (by positivity)).2 (by nlinarith))
  have hKLen : K*((1+η)*ε)≤1/16 := by
    refine (mul_le_mul_of_nonneg_left hLen hK).trans ?_
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  let f := fun z => S.value z-P z
  have hFa : AnalyticOnNhd ℂ f (closedBall (ε:ℂ) R) :=
    fun z hz => (hAnalytic z hz).sub (physicalJetPolynomial_analytic e n z)
  have hNorm (z : ℂ) (hz : z∈sphere (ε:ℂ) R) :
      ‖f z‖≤ (8*B*(1+η)^(n+1))*ε^(n+1) := by
    have hzC := sphere_subset_closedBall hz
    have hdist : ‖z-(ε:ℂ)‖≤η*ε := by simpa [Metric.mem_closedBall,dist_eq_norm,R] using hzC
    have hn : ‖z‖≤(1+η)*ε := by
      have hg := norm_add_le (z-(ε:ℂ)) (ε:ℂ)
      rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he1] at hg
      nlinarith only [hg,hdist]
    have h1 := hn.trans hLen1
    have hKZ := (mul_le_mul_of_nonneg_left hn hK).trans hKLen
    refine (S.value_error (mul_nonneg ha.le he1.le) hU b n hzC (hN _ hzC)
      (hQ _ h1) hKZ (hR _ h1)).trans ?_
    have hPow := pow_le_pow_left₀ (norm_nonneg _) hn (n+1)
    rw [mul_pow] at hPow
    nlinarith only [mul_le_mul_of_nonneg_left hPow (show 0≤8*B by positivity)]
  have hErr := actual_cauchy_jet_bound f (ε:ℂ) R hRp hFa.differentiableOn hNorm k
  have hEq :
      iteratedDeriv k (fun x : ℝ => (f (x:ℂ)).re) ε =
        iteratedDeriv k E ε-iteratedDeriv k (physicalJetPolynomial e n) ε := by
    have hFE : (fun x : ℝ => (f (x:ℂ)).re) =ᶠ[𝓝 ε]
        (fun x => E x-physicalJetPolynomial e n x) := by
      filter_upwards [hMatch] with x hx
      have hxx : (S.value (x:ℂ)).re = E x := hx
      simp [f,P,b,physicalJetPolynomial,hxx]
    rw [hFE.iteratedDeriv_eq]
    apply iteratedDeriv_sub
    · have h := (hAnalytic _ (mem_closedBall_self (mul_nonneg hη.le he1.le))).contDiffAt (n := (k:ℕ∞))
      have h1 := Complex.reCLM.contDiff.contDiffAt.comp ε
        (h.restrict_scalars ℝ |>.comp ε Complex.ofRealCLM.contDiff.contDiffAt)
      exact h1.congr_of_eventuallyEq hMatch.symm
    · have h := (physicalJetPolynomial_analytic e n (ε:ℂ)).contDiffAt (n := (k:ℕ∞))
      exact Complex.reCLM.contDiff.contDiffAt.comp ε
        (h.restrict_scalars ℝ |>.comp ε Complex.ofRealCLM.contDiff.contDiffAt)
  have hEq' := real_part_iterate (hFa _ (mem_closedBall_self (mul_nonneg hη.le he1.le))) k
  rw [hEq] at hEq'
  rw [hEq']
  refine (Complex.abs_re_le_norm _).trans (hErr.trans_eq ?_)
  change (k.factorial:ℝ)*(8*B*(1+η)^(n+1)*ε^(n+1))*(η*ε)⁻¹^k=C*ε^(n+1-k)
  have hpow : ε^(n+1)*(η*ε)⁻¹^k = η⁻¹^k*ε^(n+1-k) := by
    calc
      _ = ε^(k+(n+1-k))*((η*ε)⁻¹)^k := by rw [show k+(n+1-k)=n+1 by omega]
      _ = _ := by
        rw [pow_add, mul_inv, mul_pow,inv_pow]
        have hh : ε^k≠0 := pow_ne_zero _ he1.ne'
        have hk' : ε^k*(ε^k)⁻¹=1 := mul_inv_cancel₀ hh
        calc
          _ = (ε^k*(ε^k)⁻¹)*(η⁻¹^k*ε^(n+1-k)) := by ring
          _ = _ := by rw [hk',one_mul,inv_pow]
  calc
    _ = ((k.factorial:ℝ)*(8*B*(1+η)^(n+1)))*(ε^(n+1)*(η*ε)⁻¹^k) := by ring
    _ = _ := by rw [hpow]; dsimp [C]; ring

end CriticalChargeJets
