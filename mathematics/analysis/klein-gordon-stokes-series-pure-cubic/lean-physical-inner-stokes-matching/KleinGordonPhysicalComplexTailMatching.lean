import KleinGordonGGSZSineNormAdapter

open Set Filter MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2000000
local infixl:75 " ⋆ " => wienerConvolution

theorem inner_nonlinear_continuousOn_small_ball (d : ℕ→ℂ) (A r : ℝ) (hA : 0≤A) (hr : 0≤r)
    (hsmall : A*r≤1/4) (hd : ∀ n,‖d n‖≤A^(n+1)) (h0 : d 0=1/3) (h1 : d 1=0) :
    ContinuousOn (innerNonlinear d) (Metric.closedBall 0 r) := by
  let B := (10*A^3*r^4+2*r*r : ℝ)
  have hB : 0≤B := by unfold B;positivity
  have hL : LipschitzOnWith ⟨B,hB⟩ (innerNonlinear d) (Metric.closedBall 0 r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    rw [Metric.mem_closedBall,dist_zero_right] at hv hw
    have hn := physical_nonlinear_linearization d A r r 1 hA hr hr zero_lt_one
      (by simpa using hsmall) hd h0 h1 v w 0 (by simpa using hv) (by simpa using hw)
      (by simpa using hr) (by simpa using hv) (by simpa using hw)
    rw [wienerConvolution_zero_left,wienerConvolution_zero_left,add_zero] at hn
    have he : -innerNonlinear d v+innerNonlinear d w= -(innerNonlinear d v-innerNonlinear d w) := by abel
    rw [he,norm_neg] at hn
    simpa [dist_eq_norm,B,pow_two] using hn
  exact hL.continuousOn

/-- Complex differentiable original-inner profiles with the exact normalized
Laurent tail agree on that real tail. The second profile may be the
external Theorem 3.3 GGSZ solution after its ± real-axis pullback.
No external existence theorem is assumed by the kernel. -/
theorem physical_complex_tail_matching
    (d : ℕ→ℂ) (V W : ℂ→Wiener) (e : ℂ) (A L R0 : ℝ)
    (hA : 0≤A) (hL : 0≤L) (hR0 : 1≤R0) (he : e=Complex.I ∨ e= -Complex.I)
    (hd : ∀ n,‖d n‖≤A^(n+1)) (h0 : d 0=1/3) (h1 : d 1=0)
    (hV : ∀ x : ℝ,x>R0→
      DifferentiableAt ℂ V (x:ℂ) ∧ DifferentiableAt ℂ (deriv V) (x:ℂ) ∧
      (∀ n : ℤ,deriv (deriv V) (x:ℂ) n+((n:ℂ)^2-1)*V (x:ℂ) n= -innerNonlinear d (V (x:ℂ)) n) ∧
      ‖V (x:ℂ)-(e⁻¹*(x:ℂ)⁻¹) • leadWiener‖≤L/x^3 ∧
      ‖deriv V (x:ℂ)- (-(e⁻¹*((x:ℂ)^2)⁻¹)) • leadWiener‖≤L/x^4)
    (hW : ∀ x : ℝ,x>R0→
      DifferentiableAt ℂ W (x:ℂ) ∧ DifferentiableAt ℂ (deriv W) (x:ℂ) ∧
      (∀ n : ℤ,deriv (deriv W) (x:ℂ) n+((n:ℂ)^2-1)*W (x:ℂ) n= -innerNonlinear d (W (x:ℂ)) n) ∧
      ‖W (x:ℂ)-(e⁻¹*(x:ℂ)⁻¹) • leadWiener‖≤L/x^3 ∧
      ‖deriv W (x:ℂ)- (-(e⁻¹*((x:ℂ)^2)⁻¹)) • leadWiener‖≤L/x^4)
    (hVp : ∀ x : ℝ,x>R0→(∀ n : ℤ,n%2≠1→V (x:ℂ) n=0) ∧ (∀ n : ℤ,V (x:ℂ) (-n)= -V (x:ℂ) n))
    (hWp : ∀ x : ℝ,x>R0→(∀ n : ℤ,n%2≠1→W (x:ℂ) n=0) ∧ (∀ n : ℤ,W (x:ℂ) (-n)= -W (x:ℂ) n)) :
    ∃ R : ℝ,R0≤R ∧ ∀ x : ℝ,x>R→V (x:ℂ)=W (x:ℂ) := by
  let K := ‖leadWiener‖+L
  let R := max R0 (4*A*K+1)
  have hK : 0≤K := by unfold K;positivity
  have hRR0 : R0≤R := le_max_left _ _
  have hR : 1≤R := hR0.trans hRR0
  have hRp : 0<R := zero_lt_one.trans_le hR
  have hR4 : 4*A*K+1≤R := le_max_right _ _
  have hs : A*(K/R)≤1/4 := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hRp).2
    linarith
  let v : ℝ→Wiener := fun t=>V (t:ℂ)
  let w : ℝ→Wiener := fun t=>W (t:ℂ)
  let D1 : ℝ→Wiener := fun t=>deriv V (t:ℂ)-deriv W (t:ℂ)
  have he2 : e^2= -1 := by rcases he with rfl|rfl <;> simp [Complex.I_sq]
  have heN : ‖e‖=1 := by rcases he with rfl|rfl <;> simp
  have hlead (t : ℝ) (ht : R<t) : ‖(e⁻¹*(t:ℂ)⁻¹) • leadWiener‖=‖leadWiener‖/t := by
    have htp := hRp.trans ht
    rw [norm_smul,norm_mul,norm_inv,norm_inv,heN,Complex.norm_real,Real.norm_eq_abs,abs_of_pos htp]
    ring
  have hKb (t : ℝ) (ht : R<t) : ‖v t‖≤K/t ∧ ‖w t‖≤K/t ∧
      ‖(e⁻¹*(t:ℂ)⁻¹) • leadWiener‖≤K/t := by
    have htp := hRp.trans ht
    have htp' : 1≤t := hR.trans ht.le
    have hl : L/t^3≤L/t := div_le_div_of_nonneg_left hL htp (by nlinarith [sq_nonneg (t-1)])
    have hV' := (hV t (hRR0.trans_lt ht)).2.2.2.1
    have hW' := (hW t (hRR0.trans_lt ht)).2.2.2.1
    have hb (u : Wiener) (hu : ‖u-(e⁻¹*(t:ℂ)⁻¹) • leadWiener‖≤L/t^3) : ‖u‖≤K/t := by
      have hh := norm_add_le (u-(e⁻¹*(t:ℂ)⁻¹) • leadWiener) ((e⁻¹*(t:ℂ)⁻¹) • leadWiener)
      rw [sub_add_cancel,hlead t ht] at hh
      refine hh.trans ((add_le_add_right (hu.trans hl) _).trans_eq ?_)
      unfold K;ring
    refine ⟨hb _ hV',hb _ hW',?_⟩
    rw [hlead t ht]
    apply div_le_div_of_nonneg_right _ htp.le
    unfold K;linarith
  have hvCont : ContinuousOn v (Ioi R) := by
    intro t ht
    exact ((hV t (hRR0.trans_lt ht)).1.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hwCont : ContinuousOn w (Ioi R) := by
    intro t ht
    exact ((hW t (hRR0.trans_lt ht)).1.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hFc : ContinuousOn (fun t=>-innerNonlinear d (v t)+innerNonlinear d (w t)) (Ioi R) := by
    have hN := inner_nonlinear_continuousOn_small_ball d A (K/R) hA (by positivity) hs hd h0 h1
    apply ContinuousOn.add
    · apply ContinuousOn.neg
      exact hN.comp hvCont (fun t ht=>by rw [Metric.mem_closedBall,dist_zero_right];exact (hKb t ht).1.trans (div_le_div_of_nonneg_left hK hRp ht.le))
    · exact hN.comp hwCont (fun t ht=>by rw [Metric.mem_closedBall,dist_zero_right];exact (hKb t ht).2.1.trans (div_le_div_of_nonneg_left hK hRp ht.le))
  have hDc (n : ℤ) (t : ℝ) (ht : R<t) :
      HasDerivAt (fun t=>v t n-w t n) (D1 t n) t := by
    have hv := (hV t (hRR0.trans_lt ht)).1.hasDerivAt.complexToReal_fderiv'.comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
    have hw := (hW t (hRR0.trans_lt ht)).1.hasDerivAt.complexToReal_fderiv'.comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
    have hvr : HasDerivAt v (deriv V (t:ℂ)) t := by simpa [v,Complex.ofRealCLM_apply] using hv
    have hwr : HasDerivAt w (deriv W (t:ℂ)) t := by simpa [w,Complex.ofRealCLM_apply] using hw
    have hc := ((wienerCoordinate n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hvr.sub hwr)
    exact hc
  have hD1c (n : ℤ) (t : ℝ) (ht : R<t) :
      HasDerivAt (fun t=>D1 t n) ((-innerNonlinear d (v t)+innerNonlinear d (w t)) n-((n:ℂ)^2-1)*(v t n-w t n)) t := by
    have hv := (hV t (hRR0.trans_lt ht)).2.1.hasDerivAt.complexToReal_fderiv'.comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
    have hw := (hW t (hRR0.trans_lt ht)).2.1.hasDerivAt.complexToReal_fderiv'.comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
    have hvr : HasDerivAt (fun t:ℝ=>deriv V (t:ℂ)) (deriv (deriv V) (t:ℂ)) t := by simpa [Complex.ofRealCLM_apply] using hv
    have hwr : HasDerivAt (fun t:ℝ=>deriv W (t:ℂ)) (deriv (deriv W) (t:ℂ)) t := by simpa [Complex.ofRealCLM_apply] using hw
    have hc := ((wienerCoordinate n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hvr.sub hwr)
    have h : HasDerivAt (fun t=>D1 t n) (deriv (deriv V) (t:ℂ) n-deriv (deriv W) (t:ℂ) n) t := hc
    have heV := (hV t (hRR0.trans_lt ht)).2.2.1 n
    have heW := (hW t (hRR0.trans_lt ht)).2.2.1 n
    convert h using 1
    change -innerNonlinear d (V (t:ℂ)) n+innerNonlinear d (W (t:ℂ)) n-
      ((n:ℂ)^2-1)*(V (t:ℂ) n-W (t:ℂ) n)=deriv (deriv V) (t:ℂ) n-deriv (deriv W) (t:ℂ) n
    linear_combination -heV+heW
  have hL' (t : ℝ) (ht : R<t) := And.intro (hV t (hRR0.trans_lt ht)).2.2.2.1 (hW t (hRR0.trans_lt ht)).2.2.2.1
  have hD (t : ℝ) (ht : R<t) : ‖v t-w t‖≤(2*L)/t^3 := by
    let a := (e⁻¹*(t:ℂ)⁻¹) • leadWiener
    have heq : v t-w t=(v t-a)-(w t-a) := by abel
    rw [heq]
    refine (norm_sub_le _ _).trans ((add_le_add (hL' t ht).1 (hL' t ht).2).trans_eq (by ring))
  have hD1 (t : ℝ) (ht : R<t) : ‖D1 t‖≤(2*L)/t^4 := by
    let a := (-(e⁻¹*((t:ℂ)^2)⁻¹)) • leadWiener
    have heq : D1 t=(deriv V (t:ℂ)-a)-(deriv W (t:ℂ)-a) := by unfold D1;abel
    rw [heq]
    refine (norm_sub_le _ _).trans ((add_le_add (hV t (hRR0.trans_lt ht)).2.2.2.2 (hW t (hRR0.trans_lt ht)).2.2.2.2).trans_eq (by ring))
  obtain ⟨R',hR',hEq⟩ := physical_inner_tail_uniqueness d v w D1 e A K L R (2*L) (2*L)
    hA hK hL hR (by positivity) (by positivity) he2 hd h0 h1 hKb hL'
    (fun t ht n hn=>by unfold v w;rw [(hVp t (hRR0.trans_lt ht)).1 n hn,(hWp t (hRR0.trans_lt ht)).1 n hn,sub_self])
    (fun t ht=>by unfold v w;rw [(hVp t (hRR0.trans_lt ht)).2 1,(hWp t (hRR0.trans_lt ht)).2 1];ring)
    hDc hD1c hFc hD hD1
  exact ⟨R',hRR0.trans hR',hEq⟩

end KGActual
#print axioms KGActual.inner_nonlinear_continuousOn_small_ball
#print axioms KGActual.physical_complex_tail_matching
