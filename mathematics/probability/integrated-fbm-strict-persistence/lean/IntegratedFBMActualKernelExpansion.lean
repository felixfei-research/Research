import IntegratedFBMActualEulerLocal
namespace IntegratedFBM
noncomputable section
open Set Filter
open scoped Topology BigOperators

theorem actual_hyperbolic_expansions (x : ℝ) (hx : |x| ≤ 1) :
    |Real.cosh x - (1+x^2/2)| ≤ |x|^4 ∧
    |Real.sinh x - x| ≤ |x|^3 := by
  have h4 := Real.exp_bound (n:=4) hx (by decide)
  have hm := Real.exp_bound (n:=4) (x:= -x) (by simpa using hx) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h4 hm
  have he1 : |Real.exp x-(1+x+x^2/2+x^3/6)|≤|x|^4*(5/96) := by
    convert h4 using 1 <;> ring
  have he2 : |Real.exp (-x)-(1-x+x^2/2-x^3/6)|≤|x|^4*(5/96) := by
    convert hm using 1 <;> ring
  have hsum := abs_add_le (Real.exp x-(1+x+x^2/2+x^3/6)) (Real.exp (-x)-(1-x+x^2/2-x^3/6))
  have hdiff := abs_sub (Real.exp x-(1+x+x^2/2+x^3/6)) (Real.exp (-x)-(1-x+x^2/2-x^3/6))
  constructor
  · have E : Real.cosh x-(1+x^2/2) =
        ((Real.exp x-(1+x+x^2/2+x^3/6))+(Real.exp (-x)-(1-x+x^2/2-x^3/6)))/2 := by
        rw [Real.cosh_eq]; ring
    rw [E,abs_div,abs_of_pos (by norm_num : 0<(2:ℝ))]
    have H := hsum.trans (add_le_add he1 he2)
    nlinarith [show 0≤|x|^4 by positivity]
  · have E : Real.sinh x-x =
        ((Real.exp x-(1+x+x^2/2+x^3/6))-(Real.exp (-x)-(1-x+x^2/2-x^3/6)))/2+x^3/6 := by
        rw [Real.sinh_eq]; ring
    rw [E]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : 0<(2:ℝ)),abs_div,abs_of_pos (by norm_num : 0<(6:ℝ)),abs_pow]
    have H := hdiff.trans (add_le_add he1 he2)
    have hpow : |x|^4≤|x|^3 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) hx
    linarith [show 0≤|x|^3 by positivity]

theorem actual_sinh_sq_expansion (x : ℝ) (hx : |x|≤1) :
    |Real.sinh x^2-x^2|≤3*|x|^4 := by
  have H := (actual_hyperbolic_expansions x hx).2
  have h3 : |x|^3≤|x| := by
    have P : |x|^2≤1 := pow_le_one₀ (abs_nonneg _) hx
    simpa [pow_succ,pow_two,mul_assoc] using mul_le_of_le_one_left (abs_nonneg x) P
  have e : |Real.sinh x+x|≤3*|x| := by
    have E : Real.sinh x+x=(Real.sinh x-x)+2*x := by ring
    rw [E]
    calc
      _≤|Real.sinh x-x|+|2*x| := abs_add_le _ _
      _≤3*|x| := by rw [abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]; linarith
  rw [show Real.sinh x^2-x^2=(Real.sinh x-x)*(Real.sinh x+x) by ring, abs_mul]
  calc
    _≤ |x|^3*(3*|x|) := mul_le_mul H e (abs_nonneg _) (by positivity)
    _=3*|x|^4 := by ring

def lampertiKernelCoeff (H : ℝ) : ℝ :=
  Real.pi^2*(1/2 - 1/(Real.sin (Real.pi*H))^2)

theorem actual_kernel_den_pos {H : ℝ} (hH : 0<H) (hH' : H<1) (x : ℝ) :
    0 < Real.sinh (Real.pi*x)^2 + Real.sin (Real.pi*H)^2 := by
  have S : 0<Real.sin (Real.pi*H) := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hH)
    (by nlinarith [mul_lt_mul_of_pos_left hH' Real.pi_pos])
  positivity

theorem actual_kernel_continuous {H : ℝ} (hH : 0<H) (hH' : H<1) :
    Continuous (normalizedLampertiKernel H) := by
  unfold normalizedLampertiKernel
  apply Continuous.div
  · exact (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).mul continuous_const
  · exact ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).pow 2).add continuous_const
  · intro x
    exact ne_of_gt (actual_kernel_den_pos hH hH' x)

theorem actual_kernel_expansion {H : ℝ} (hH : 0<H) (hH' : H<1) :
    ∃ C δ : ℝ, 0≤C ∧ 0<δ ∧ δ≤1 ∧ ∀ x, |x|≤δ →
      |normalizedLampertiKernel H x - (1+lampertiKernelCoeff H*x^2)|≤C*|x|^4 := by
  let d := Real.sin (Real.pi*H)^2
  let b : ℝ := 1/2-1/d
  let δ : ℝ := min 1 (1/Real.pi)
  have hs : 0<Real.sin (Real.pi*H) := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hH)
    (by nlinarith [mul_lt_mul_of_pos_left hH' Real.pi_pos])
  have hd : 0<d := by unfold d; positivity
  have hδ : 0<δ := lt_min zero_lt_one (div_pos zero_lt_one Real.pi_pos)
  refine ⟨(d+3+4*|b|)/d*Real.pi^4,δ,by positivity,hδ,min_le_left _ _,?_⟩
  intro x hx
  let y := Real.pi*x
  have hy : |y|≤1 := by
    unfold y
    rw [abs_mul,abs_of_pos Real.pi_pos]
    have E := (le_div_iff₀ Real.pi_pos).mp (hx.trans (min_le_right _ _))
    linarith
  have hc := (actual_hyperbolic_expansions y hy).1
  have hs2 := actual_sinh_sq_expansion y hy
  have h4 : |y|^4 ≤ y^2 := by
    rw [show |y|^4=(|y|^2)^2 by ring,sq_abs]
    have H : y^2≤1 := by rw [←sq_abs]; exact pow_le_one₀ (abs_nonneg _) hy
    nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr H)]
  have Hs : |Real.sinh y^2|≤4*y^2 := by
    calc
      _=|(Real.sinh y^2-y^2)+y^2| := by ring_nf
      _≤|Real.sinh y^2-y^2|+|y^2| := abs_add_le _ _
      _≤4*y^2 := by rw [abs_of_nonneg (sq_nonneg y)]; linarith
  have hdE : d*b=d/2-1 := by
    unfold b
    field_simp
  have den : 0<Real.sinh y^2+d := by positivity
  have denbound : d≤Real.sinh y^2+d := le_add_of_nonneg_left (sq_nonneg _)
  have eq : normalizedLampertiKernel H x - (1+lampertiKernelCoeff H*x^2) =
      (d*(Real.cosh y-(1+y^2/2))-(Real.sinh y^2-y^2)-b*y^2*Real.sinh y^2)/(Real.sinh y^2+d) := by
    unfold normalizedLampertiKernel lampertiKernelCoeff
    change Real.cosh y*d/(Real.sinh y^2+d)-(1+(Real.pi^2*b)*x^2)=_
    have hbx : Real.pi^2*b*x^2=b*y^2 := by unfold y; ring
    rw [hbx]
    apply (eq_div_iff (ne_of_gt den)).2
    field_simp [ne_of_gt den]
    -- After denominator cancellation use exact coefficient identity.
    nlinarith [show d*b*y^2=(d/2-1)*y^2 by rw [hdE]]
  rw [eq,abs_div,abs_of_pos den]
  have bterm : |b*y^2*Real.sinh y^2|≤4*|b| *|y|^4 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg y)]
    calc
      _≤|b| *y^2*(4*y^2) := mul_le_mul_of_nonneg_left Hs (by positivity)
      _=4*|b| *|y|^4 := by rw [show |y|^4=(|y|^2)^2 by ring,sq_abs]; ring
  have dterm : |d*(Real.cosh y-(1+y^2/2))|≤d*|y|^4 := by
    rw [abs_mul,abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left hc hd.le
  have num : |d*(Real.cosh y-(1+y^2/2))-(Real.sinh y^2-y^2)-b*y^2*Real.sinh y^2|≤
      (d+3+4*|b|)*|y|^4 := by
    refine (abs_sub _ _).trans ?_
    have H := abs_sub (d*(Real.cosh y-(1+y^2/2))) (Real.sinh y^2-y^2)
    nlinarith [H,dterm,hs2,bterm]
  have R : (d+3+4*|b|)*|y|^4 ≥ 0 := by positivity
  calc
    _≤(d+3+4*|b|)*|y|^4/(Real.sinh y^2+d) := div_le_div_of_nonneg_right num den.le
    _≤(d+3+4*|b|)*|y|^4/d := div_le_div_of_nonneg_left R hd denbound
    _=(d+3+4*|b|)/d*Real.pi^4*|x|^4 := by unfold y; rw [abs_mul,abs_of_pos Real.pi_pos,mul_pow]; ring
end
end IntegratedFBM
#print axioms IntegratedFBM.actual_hyperbolic_expansions
#print axioms IntegratedFBM.actual_sinh_sq_expansion
#print axioms IntegratedFBM.actual_kernel_continuous
#print axioms IntegratedFBM.actual_kernel_expansion
