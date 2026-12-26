import KleinGordonGlobalRealRay

open scoped ENNReal NNReal
open MeasureTheory Set
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

theorem shiftedOddCoefficient_growth (c : ℕ→ℂ) (C q : ℝ) (hq : 0≤q)
    (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    ∃ L : ℝ, 1≤L ∧ ∀ n,‖shiftedOddCoefficient c n‖≤L^(n+1) := by
  let L := max 1 (max q (C*q^3))
  have hL : 1≤L := le_max_left _ _
  have hqL : q≤L := (le_max_left _ _).trans (le_max_right _ _)
  have hCL : C*q^3≤L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,hL,?_⟩
  intro n
  unfold shiftedOddCoefficient
  by_cases h : Odd (n+3)
  · simp only [if_pos h]
    refine (hc (n+3) (by omega) h).trans ?_
    rw [pow_add,show C*(q^n*q^3)=(C*q^3)*q^n by ring,pow_succ L n,mul_comm (L^n)]
    exact mul_le_mul hCL (pow_le_pow_left₀ hq hqL _) (by positivity) (by linarith)
  · simp [h,show 0≤L^ (n+1) by positivity]

/-- The globally continued real-ray field starts with the actual normalized
holomorphic Borel germ, not an arbitrary input seed. It satisfies the complete
nonlinear integral source equation at every finite nonnegative ray parameter
and remains continuous along that ray. This is not yet holomorphic
continuation in the complex direction variable. -/
theorem actual_holomorphic_germ_global_real_ray (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p : ℂ) (hp : p.im≠0) :
    ∃ a : ℝ, 0<a ∧ ∃ f : ℝ→Wiener, Causal f ∧ RayOdd f ∧ ContinuousOn f (Ici 0) ∧
      (∀ t∈Icc 0 a, f t=p • (actualWienerSeries c).sum ((t:ℂ)*p)) ∧
      (∀ t : ℝ,0≤t→Summable (fun n=>‖shiftedOddCoefficient c n • rayFold f (n+3) t‖)) ∧
      ∀ t : ℝ,0≤t→∀ n : ℤ, ((p*(t:ℂ))^2-((n:ℂ)^2-1))*f t n=rayNonlinear (shiftedOddCoefficient c) f t n := by
  obtain ⟨T,hT,hEq⟩ := actual_holomorphic_germ_integral_equation c C q hc3 hC hq hc
  obtain ⟨S,hS,hSU,hSG⟩ := actual_source_common_radius c C q hC hq hc
  obtain ⟨Q,hQ,hQcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  let R := T+S
  have hR : 0<R := by dsimp [R];positivity
  let a := 1/(2*R*‖p‖+1)
  have ha : 0<a := by dsimp [a];positivity
  have hsmall : R*a*‖p‖<1 := by
    dsimp [a]
    rw [show R*(1/(2*R*‖p‖+1))*‖p‖=R*‖p‖/(2*R*‖p‖+1) by ring]
    apply (div_lt_one (by positivity : 0<2*R*‖p‖+1)).2
    nlinarith [mul_nonneg hR.le (norm_nonneg p)]
  have hray : ∀ t∈Icc 0 a,R*‖((t:ℂ)*p)‖<1 := by
    intro t ht
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hR.le) (norm_nonneg p)).trans_lt hsmall
  let u : ℝ→Wiener := fun t=>p • (actualWienerSeries c).sum ((t:ℂ)*p)
  have hu : ContinuousOn u (Icc 0 a) := by
    apply continuousOn_const.smul
    apply FormalMultilinearSeries.continuousOn.comp
    · exact (Complex.continuous_ofReal.mul continuous_const).continuousOn
    · intro t ht
      have hSsmall : S*‖(t:ℂ)*p‖<1 := (mul_le_mul_of_nonneg_right (by dsimp [R];linarith : S≤R) (norm_nonneg _)).trans_lt (hray t ht)
      have hnorm : ‖(t:ℂ)*p‖<1/S := (lt_div_iff₀ hS).2 (by simpa [mul_comm] using hSsmall)
      have hb := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0<1/S)).2 hnorm
      rw [EMetric.mem_ball,edist_dist,dist_zero_right]
      exact hb.trans_le hSU
  let seed : ℝ→Wiener := (Icc 0 a).indicator u
  have he : ∀ t∈Icc 0 a,seed t=p • (actualWienerSeries c).sum ((t:ℂ)*p) := fun t ht=>indicator_of_mem ht u
  have hseedC : Causal seed := by
    intro t ht
    exact indicator_of_notMem (show t∉Icc 0 a from fun he=>not_le_of_gt ht he.1) u
  have hseedZ : ∀ t>a,seed t=0 := by
    intro t ht
    exact indicator_of_notMem (show t∉Icc 0 a from fun he=>not_le_of_gt ht he.2) u
  have hseedO : RayOdd seed := by
    intro t n hn
    by_cases ht : t∈Icc 0 a
    · rw [he t ht,lp.coeFn_smul,Pi.smul_apply,actual_wiener_even_mode_zero c _ n (by omega),smul_zero]
    · change ((Icc 0 a).indicator u t) n=0
      rw [indicator_of_notMem ht]
      rfl
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  let L := max Q (max 0 B)
  have hL : 1≤L := hQ.trans (le_max_left _ _)
  have hBL : B≤L := (le_max_right _ _).trans (le_max_right _ _)
  have hQL : Q≤L := le_max_left _ _
  have hseedB : ∀ t,‖seed t‖≤L := by
    intro t
    by_cases ht : t∈Icc 0 a
    · change ‖(Icc 0 a).indicator u t‖≤_
      rw [indicator_of_mem ht]
      exact (hB t ht).trans hBL
    · change ‖(Icc 0 a).indicator u t‖≤_
      rw [indicator_of_notMem ht,norm_zero]
      linarith
  have hseedI : BoundedIntegrable seed := ⟨(integrable_indicator_iff measurableSet_Icc).2 hu.integrableOn_Icc,L,by linarith,hseedB⟩
  have hseedCont : ContinuousOn seed (Icc 0 a) := hu.congr (fun t ht=>indicator_of_mem ht u)
  have hcoef : ∀ n,‖shiftedOddCoefficient c n‖≤L^(n+1) :=
    fun n=>(hQcoef n).trans (pow_le_pow_left₀ (by linarith) hQL _)
  have hodd : ∀ n, ¬Odd (n+3)→shiftedOddCoefficient c n=0 := fun n hn=>if_neg hn
  have hseedState : RayState (shiftedOddCoefficient c) p a seed := by
    refine ⟨hseedI,hseedC,hseedZ,hseedCont,hseedO,?_⟩
    intro t ht n
    have hTsmall : T*‖(t:ℂ)*p‖<1 := (mul_le_mul_of_nonneg_right (by dsimp [R];linarith : T≤R) (norm_nonneg _)).trans_lt (hray t ht)
    obtain ⟨hs,_,hmode⟩ := hEq ((t:ℂ)*p) hTsmall
    have hsrc := actual_ray_source_matches_complex c (actualWienerSeries c).sum p seed a hseedC he t ht hs
    rw [he t ht,hsrc,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply]
    change ((p*(t:ℂ))^2-((n:ℂ)^2-1))*(p*((actualWienerSeries c).sum ((t:ℂ)*p) n))=p*nonlinearAnalyticSource c (actualWienerSeries c).sum ((t:ℂ)*p) n
    rw [mul_comm p (t:ℂ),←mul_assoc,mul_comm _ p,mul_assoc,hmode n]
  obtain ⟨f,hfC,hfO,hfe,hfCont,hfSum,hfEq⟩ := actual_global_real_ray_of_seed (shiftedOddCoefficient c) p hp a ha seed hseedState L hL
    (fun t _=>hseedB t) hcoef hodd
  exact ⟨a,ha,f,hfC,hfO,hfCont,fun t ht=>(hfe t ht.2).trans (he t ht),hfSum,hfEq⟩

end KGActual

#print axioms KGActual.actual_holomorphic_germ_global_real_ray
