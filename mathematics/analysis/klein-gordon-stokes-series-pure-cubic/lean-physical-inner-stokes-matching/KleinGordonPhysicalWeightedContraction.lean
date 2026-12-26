import KleinGordonPhysicalNoncentralDecay
import KleinGordonCentralEulerDecay

open Set Filter MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2500000
local infixl:75 " ⋆ " => wienerConvolution

/-- The exact normalized original physical inner difference is contractive
in x³-weighted Wiener norm on a sufficiently large real-axis tail.
The central Euler mode and all noncentral oscillators use different
inverses; the genuine quartic-order nonlinear remainder is retained. -/
theorem physical_weighted_difference_step
    (d : ℕ→ℂ) (v w D1 : ℝ→Wiener) (e : ℂ) (A K L R M M1 : ℝ)
    (hA : 0≤A) (hK : 0≤K) (hL : 0≤L) (hR : 1≤R) (hM : 0≤M) (hM1 : 0≤M1)
    (he : e^2= -1) (hsmall : A*(K/R)≤1/4)
    (hd : ∀ n,‖d n‖≤A^(n+1)) (h0 : d 0=1/3) (h1 : d 1=0)
    (hKbound : ∀ t>R,‖v t‖≤K/t ∧ ‖w t‖≤K/t ∧
      ‖(e⁻¹*(t:ℂ)⁻¹) • leadWiener‖≤K/t)
    (hLbound : ∀ t>R,‖v t-(e⁻¹*(t:ℂ)⁻¹) • leadWiener‖≤L/t^3 ∧
      ‖w t-(e⁻¹*(t:ℂ)⁻¹) • leadWiener‖≤L/t^3)
    (hOdd : ∀ t>R,∀ n : ℤ,n%2≠1→v t n-w t n=0)
    (hSine : ∀ t>R,v t (-1)-w t (-1)= -(v t 1-w t 1))
    (hDc : ∀ n,∀ t>R, HasDerivAt (fun t=>v t n-w t n) (D1 t n) t)
    (hD1c : ∀ n,∀ t>R, HasDerivAt (fun t=>D1 t n)
      ((-innerNonlinear d (v t)+innerNonlinear d (w t)) n-((n:ℂ)^2-1)*(v t n-w t n)) t)
    (hFc : ContinuousOn (fun t=>-innerNonlinear d (v t)+innerNonlinear d (w t)) (Ioi R))
    (hD : ∀ t>R,‖v t-w t‖≤M/t^3) (hD1 : ∀ t>R,‖D1 t‖≤M1/t^4) :
    let C := 10*A^3*K^4+2*K*L
    let J := K^2+C
    ∀ x>R,‖v x-w x‖≤
      (2*(7/30)*(K^2*J/(4*R)+C/R^2)+J/(4*R))*M/x^3 := by
  let D : ℝ→Wiener := fun t=>v t-w t
  let F : ℝ→Wiener := fun t=>-innerNonlinear d (v t)+innerNonlinear d (w t)
  let a : ℝ→Wiener := fun t=>(e⁻¹*(t:ℂ)⁻¹) • leadWiener
  let C := 10*A^3*K^4+2*K*L
  let J := K^2+C
  have hRp : 0<R := zero_lt_one.trans_le hR
  have hCp : 0≤C := by unfold C;positivity
  have hJp : 0≤J := by unfold J;positivity
  have hRem (t : ℝ) (ht : R<t) : ‖F t+((a t⋆a t)⋆D t)‖≤C/t^4*‖D t‖ := by
    obtain ⟨hv,hw,ha⟩ := hKbound t ht
    obtain ⟨hva,hwa⟩ := hLbound t ht
    have hs : A*(K/t)≤1/4 := by
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hK hRp ht.le) hA).trans hsmall
    exact physical_nonlinear_linearization d A K L t hA hK hL (hRp.trans ht) hs hd h0 h1
      (v t) (w t) (a t) hv hw ha hva hwa
  have haNorm (t : ℝ) (ht : R<t) : ‖a t⋆a t‖≤K^2/t^2 := by
    have hp := hRp.trans ht
    have ha := (hKbound t ht).2.2
    refine (wienerConvolution_norm_le _ _).trans ((mul_le_mul ha ha (norm_nonneg _) (by positivity)).trans_eq ?_)
    ring
  have hF (t : ℝ) (ht : R<t) : ‖F t‖≤(J*M)/t^5 := by
    have hp := hRp.trans ht
    have htp : 1≤t := hR.trans ht.le
    have hdec := hD t ht
    have hsum := norm_add_le (F t+((a t⋆a t)⋆D t)) (-((a t⋆a t)⋆D t))
    have heq : F t+((a t⋆a t)⋆D t)+(-((a t⋆a t)⋆D t))=F t := by abel
    rw [heq,norm_neg] at hsum
    refine hsum.trans ((add_le_add (hRem t ht) ((wienerConvolution_norm_le _ _).trans
      (mul_le_mul_of_nonneg_right (haNorm t ht) (norm_nonneg _)))).trans ?_)
    have ht2 : C/t^4≤C/t^2 := by
      apply div_le_div_of_nonneg_left hCp (by positivity)
      nlinarith [mul_nonneg (show 0≤t^2-1 by nlinarith) (sq_nonneg t)]
    calc
      _ ≤ C/t^2*‖D t‖+K^2/t^2*‖D t‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_right ht2 (norm_nonneg _)) _
      _ = (J/t^2)*‖D t‖ := by unfold J;ring
      _ ≤ (J/t^2)*(M/t^3) := mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = _ := by field_simp <;> ring
  have hPerp := physical_noncentral_decay D D1 F R M M1 (J*M) hRp hM hM1 (by positivity)
    hDc hD1c hOdd hD hD1 hFc hF
  let f : ℝ→ℂ := fun t=>F t 1-((6/t^2:ℝ):ℂ)*D t 1
  let H := K^2*J/(4*R)+C/R^2
  have hHp : 0≤H := by unfold H;positivity
  have hfc : ContinuousOn f (Ioi R) := by
    unfold f
    apply ContinuousOn.sub
    · exact (wienerCoordinate 1).continuous.comp_continuousOn hFc
    · apply ContinuousOn.mul
      · exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.div
          ((continuous_id.pow 2).continuousOn) (fun t ht=>pow_ne_zero _ (hRp.trans ht).ne'))
      · exact fun t ht=>(hDc 1 t ht).continuousAt.continuousWithinAt
  have hf (t : ℝ) (ht : R<t) : ‖f t‖≤(H*M)/t^5 := by
    have hp := hRp.trans ht
    have hlin := physical_central_linearization (D t) e t hp he (hSine t ht)
    change (-((a t⋆a t)⋆D t)) 1=((6/t^2:ℝ):ℂ)*D t 1+
      (-((a t⋆a t)⋆physicalCentralComplement (D t))) 1 at hlin
    have hb : f t=(F t+((a t⋆a t)⋆D t)) 1+(-((a t⋆a t)⋆physicalCentralComplement (D t))) 1 := by
      unfold f
      change F t 1-((6/t^2:ℝ):ℂ)*D t 1=F t 1+((a t⋆a t)⋆D t) 1-
        ((a t⋆a t)⋆physicalCentralComplement (D t)) 1
      change -((a t⋆a t)⋆D t) 1=((6/t^2:ℝ):ℂ)*D t 1-((a t⋆a t)⋆physicalCentralComplement (D t)) 1 at hlin
      linear_combination hlin
    rw [hb]
    have hB1 : ‖(F t+((a t⋆a t)⋆D t)) 1‖≤C/t^4*‖D t‖ :=
      (lp.norm_apply_le_norm (by simp) _ 1).trans (hRem t ht)
    have hB2 : ‖(-((a t⋆a t)⋆physicalCentralComplement (D t))) 1‖≤K^2/t^2*(J*M/(4*t^4)) := by
      refine (lp.norm_apply_le_norm (by simp) _ 1).trans ?_
      rw [norm_neg]
      exact (wienerConvolution_norm_le _ _).trans
        (mul_le_mul (haNorm t ht) (hPerp t ht) (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add hB1 hB2).trans ?_)
    have hterm1 : C/t^4*‖D t‖≤(C/R^2)*M/t^5 := by
      refine (mul_le_mul_of_nonneg_left (hD t ht) (by positivity)).trans ?_
      have hh : C/t^2≤C/R^2 := div_le_div_of_nonneg_left hCp (by positivity) (pow_le_pow_left₀ hRp.le ht.le _)
      calc
        _ = (C/t^2)*M/t^5 := by field_simp <;> ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hM) (by positivity)
    have hterm2 : K^2/t^2*(J*M/(4*t^4))≤(K^2*J/(4*R))*M/t^5 := by
      have hh : (K^2*J/4)/t≤(K^2*J/4)/R := div_le_div_of_nonneg_left (by positivity) hRp ht.le
      calc
        _ = ((K^2*J/4)/t)*M/t^5 := by field_simp <;> ring
        _ ≤ ((K^2*J/4)/R)*M/t^5 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hM) (by positivity)
        _ = _ := by ring
    exact (add_le_add hterm1 hterm2).trans_eq (by unfold H;ring)
  let M' := max M M1
  have hcent := central_euler_decay_bound (fun t=>D t 1) (fun t=>D1 t 1) f R M' (H*M)
    hRp (hM.trans (le_max_left _ _)) (by positivity) hfc (hDc 1) (fun t ht=>by
      have h := hD1c 1 t ht
      change HasDerivAt (fun t=>D1 t 1) (F t 1-(((1:ℤ):ℂ)^2-1)*D t 1) t at h
      convert h using 1
      unfold f;norm_num <;> ring)
    (fun t ht=>(lp.norm_apply_le_norm (by simp) _ 1).trans ((hD t ht).trans (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg (hRp.trans ht).le _))))
    (fun t ht=>(lp.norm_apply_le_norm (by simp) _ 1).trans ((hD1 t ht).trans (div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg (hRp.trans ht).le _)))) hf
  dsimp only
  intro x hx
  change ‖D x‖≤(2*(7/30)*H+J/(4*R))*M/x^3
  refine (physicalCentral_split_norm (D x) (hSine x hx)).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (hcent x hx) (by norm_num : (0:ℝ)≤2)) (hPerp x hx)).trans ?_)
  have hxp := hRp.trans hx
  have htail : J*M/(4*x^4)≤(J/(4*R))*M/x^3 := by
    have hh : (J/4)/x≤(J/4)/R := div_le_div_of_nonneg_left (by positivity) hRp hx.le
    calc
      _ = ((J/4)/x)*M/x^3 := by field_simp <;> ring
      _ ≤ ((J/4)/R)*M/x^3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hM) (by positivity)
      _ = _ := by ring
  exact (add_le_add_left htail _).trans_eq (by ring)

end KGActual
#print axioms KGActual.physical_weighted_difference_step
