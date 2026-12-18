import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Intervals

namespace SignedTFIM
open Filter
open scoped Topology BigOperators

noncomputable def spinTransitionPlus (v K : ℝ) (s : Bool) : ℝ :=
  (1+Real.tanh (v+K*(if s then 1 else -1)))/2

theorem spinTransitionPlus_sharp_arbitrary_field (v K : ℝ) (hk : 0 ≤ K) :
    0 ≤ spinTransitionPlus v K true-spinTransitionPlus v K false ∧
    spinTransitionPlus v K true-spinTransitionPlus v K false ≤ Real.tanh K := by
  have hP : Real.cosh (v+K)*Real.cosh (v-K) = (Real.cosh K)^2+(Real.sinh v)^2 := by
    rw [Real.cosh_add,Real.cosh_sub]
    calc
      _ = (Real.cosh v)^2*(Real.cosh K)^2-(Real.sinh v)^2*(Real.sinh K)^2 := by ring
      _ = _ := by rw [Real.cosh_sq v,Real.cosh_sq K]; ring
  have hD : Real.tanh (v+K)-Real.tanh (v-K) =
      2*Real.sinh K*Real.cosh K/(Real.cosh (v+K)*Real.cosh (v-K)) := by
    rw [Real.tanh_eq_sinh_div_cosh,Real.tanh_eq_sinh_div_cosh,
      div_sub_div _ _ (Real.cosh_pos _).ne' (Real.cosh_pos _).ne']
    congr 1
    rw [Real.sinh_add,Real.sinh_sub,Real.cosh_add,Real.cosh_sub]
    calc
      _ = 2*Real.sinh K*Real.cosh K*((Real.cosh v)^2-(Real.sinh v)^2) := by ring
      _ = _ := by rw [Real.cosh_sq_sub_sinh_sq]; ring
  have E : spinTransitionPlus v K true-spinTransitionPlus v K false =
    Real.sinh K*Real.cosh K/(Real.cosh (v+K)*Real.cosh (v-K)) := by
    unfold spinTransitionPlus
    simp only [if_true,Bool.false_eq_true,if_false,mul_one,mul_neg,mul_one,← sub_eq_add_neg]
    calc
      _ = (Real.tanh (v+K)-Real.tanh (v-K))/2 := by ring
      _ = _ := by rw [hD]; ring
  rw [E]
  have hs : 0 ≤ Real.sinh K := Real.sinh_nonneg_iff.mpr hk
  have hc := Real.cosh_pos K
  have hp := mul_pos (Real.cosh_pos (v+K)) (Real.cosh_pos (v-K))
  refine ⟨div_nonneg (mul_nonneg hs hc.le) hp.le, ?_⟩
  rw [Real.tanh_eq_sinh_div_cosh]
  apply (div_le_div_iff₀ hp hc).mpr
  rw [hP]
  nlinarith only [mul_nonneg hs (sq_nonneg (Real.sinh v))]

theorem scaled_coth_limit (a : ℝ) (ha : a ≠ 0) :
    Tendsto (fun δ : ℝ => δ*(Real.cosh (a*δ)/Real.sinh (a*δ)))
      (𝓝[>] 0) (𝓝 (1/a)) := by
  have hD : HasDerivAt (fun δ : ℝ => Real.sinh (a*δ)) a 0 := by
    simpa using (Real.hasDerivAt_sinh (a*0)).comp 0 ((hasDerivAt_id 0).const_mul a)
  have hs : Tendsto (fun δ : ℝ => Real.sinh (a*δ)/δ) (𝓝[>] 0) (𝓝 a) := by
    simpa [div_eq_mul_inv, mul_comm] using hD.tendsto_slope_zero_right
  have hc : Tendsto (fun δ : ℝ => Real.cosh (a*δ)) (𝓝[>] 0) (𝓝 1) := by
    have hc₀ : ContinuousAt (fun δ : ℝ => Real.cosh (a*δ)) 0 := by fun_prop
    simpa using hc₀.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have h := hc.div hs ha
  apply h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  change Real.cosh (a*δ)/(Real.sinh (a*δ)/δ) = δ*(Real.cosh (a*δ)/Real.sinh (a*δ))
  by_cases hsinh : Real.sinh (a*δ)=0
  · simp [hsinh]
  · field_simp [hδ'.ne',hsinh]

noncomputable def cycleWeightedRow (η γ δ : ℝ) : ℝ :=
  δ/2*(Real.cosh ((2*η-γ)*δ/2)/Real.sinh ((2*η-γ)*δ/2)+
    Real.cosh ((2*η+γ)*δ/2)/Real.sinh ((2*η+γ)*δ/2))

theorem cycleWeightedRow_limit (η γ : ℝ) (hη : 0 < η) (hγ : 0 ≤ γ) (hlt : γ < 2*η) :
    Tendsto (cycleWeightedRow η γ) (𝓝[>] 0) (𝓝 (4*η/(4*η^2-γ^2))) := by
  have he₁ : (2*η-γ)/2 ≠ 0 := by linarith
  have he₂ : (2*η+γ)/2 ≠ 0 := by linarith
  have h := ((scaled_coth_limit _ he₁).add (scaled_coth_limit _ he₂)).div_const 2
  convert h using 1
  · funext δ
    unfold cycleWeightedRow
    rw [show (2*η-γ)*δ/2 = ((2*η-γ)/2)*δ by ring,
        show (2*η+γ)*δ/2 = ((2*η+γ)/2)*δ by ring]
    ring
  · congr 1
    have h1 : 2*η-γ ≠ 0 := by linarith
    have h2 : 2*η+γ ≠ 0 := by linarith
    have hx : 1/((2*η-γ)/2) = 2/(2*η-γ) := by field_simp [h1]
    have hy : 1/((2*η+γ)/2) = 2/(2*η+γ) := by field_simp [h2]
    rw [hx,hy]
    have hd : 4*η^2-γ^2 = (2*η-γ)*(2*η+γ) := by ring
    have invAdd (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
        (2/x+2/y)/2=(x+y)/(x*y) := by field_simp; ring
    rw [hd, invAdd _ _ h1 h2]
    congr 1
    ring

theorem cycleWeightedRow_sharpCoercivity (η W γ : ℝ)
    (hW : 0 < W) (hη : W < η) (hγ : 0 ≤ γ)
    (hg : γ < 2*Real.sqrt (η*(η-W))) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), cycleWeightedRow η γ δ < W⁻¹ := by
  have hη0 : 0 < η := hW.trans hη
  have hh : 0 < η*(η-W) := mul_pos hη0 (sub_pos.mpr hη)
  have hs := Real.sq_sqrt hh.le
  have hsp := Real.sqrt_pos.mpr hh
  have hs' : γ^2 < 4*η*(η-W) := by
    nlinarith [mul_pos (sub_pos.mpr hg) (show 0 < 2*Real.sqrt (η*(η-W))+γ by linarith)]
  have hlt : γ < 2*η := by
    by_contra hn
    have hm : 0 ≤ (γ-2*η)*(γ+2*η) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_pos hW hη0]
  have hd : 0 < 4*η^2-γ^2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < 2*η+γ by linarith)]
  apply (cycleWeightedRow_limit η γ hη0 hγ hlt).eventually_lt tendsto_const_nhds
  rw [inv_eq_one_div,div_lt_div_iff₀ hd hW]
  nlinarith


theorem twoArcGeom_sum (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    (∑ d ∈ Finset.range M, (q^d+q^(M-d))) ≤ (1+q)/(1-q) := by
  have hreflect : (∑ d ∈ Finset.range M, q^(M-d)) = (∑ d ∈ Finset.range M, q^(d+1)) := by
    rw [← Finset.sum_range_reflect (fun d => q^(d+1)) M]
    apply Finset.sum_congr rfl
    intro d hd
    have hd' := Finset.mem_range.mp hd
    congr 1
    omega
  rw [Finset.sum_add_distrib,hreflect]
  simp only [pow_succ,← Finset.sum_mul]
  have hcombine : ∀ S : ℝ, S+S*q=S*(1+q) := by intro S; ring
  rw [hcombine]
  have H : (∑ d ∈ Finset.range M, q^d) ≤ 1/(1-q) := by
    rw [geom_sum_eq hq1.ne]
    have hz : (q^M-1)/(q-1)=(1-q^M)/(1-q) := by
      have e₁ : q-1 ≠ 0 := by linarith
      have e₂ : 1-q ≠ 0 := by linarith
      field_simp
      ring
    rw [hz]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq M]) (by linarith)
  calc
    _ ≤ (1/(1-q))*(1+q) := mul_le_mul_of_nonneg_right H (by positivity)
    _ = _ := by ring

theorem coth_eq_geomRatio (x : ℝ) (hx : 0 < x) :
    (1+Real.exp (-2*x))/(1-Real.exp (-2*x)) = Real.cosh x / Real.sinh x := by
  have hq : Real.exp (-2*x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs := (Real.sinh_pos_iff.mpr hx)
  apply (div_eq_div_iff (show 1-Real.exp (-2*x) ≠ 0 by linarith) hs.ne').mpr
  rw [Real.cosh_eq,Real.sinh_eq,show -2*x = -x + -x by ring,Real.exp_add]
  rw [show Real.exp (-x) = (Real.exp x)⁻¹ from Real.exp_neg x]
  field_simp [Real.exp_ne_zero]

theorem exp_cosh_arc (η γ δ : ℝ) (d : ℕ) :
    Real.exp (-2*η*(d*δ))*Real.cosh (γ*(d*δ)) =
      ((Real.exp (-(2*η-γ)*δ))^d+(Real.exp (-(2*η+γ)*δ))^d)/2 := by
  rw [Real.cosh_eq,← mul_div_assoc,mul_add,← Real.exp_add,← Real.exp_add,
    ← Real.exp_nat_mul,← Real.exp_nat_mul]
  congr 1
  · congr 1
    · congr 1; ring
    · congr 1; ring

theorem twoArcWeightedRow_bound (η γ δ : ℝ) (hη : 0 < η) (hγ : 0 ≤ γ)
    (hlt : γ < 2*η) (hδ : 0 < δ) (M : ℕ) (C dW : ℕ → ℝ)
    (hW₁ : ∀ d ∈ Finset.range M, |dW d| ≤ γ*(d*δ))
    (hW₂ : ∀ d ∈ Finset.range M, |dW d| ≤ γ*((M-d : ℕ)*δ))
    (hC : ∀ d ∈ Finset.range M, |C d| ≤
      Real.exp (-2*η*(d*δ))+Real.exp (-2*η*((M-d : ℕ)*δ))) :
    δ*(∑ d ∈ Finset.range M, |C d| * Real.cosh (dW d)) ≤ cycleWeightedRow η γ δ := by
  let q := Real.exp (-(2*η-γ)*δ)
  let r := Real.exp (-(2*η+γ)*δ)
  have hq : 0 < q := Real.exp_pos _
  have hr : 0 < r := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) hδ)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) hδ)
  have H (d : ℕ) (hd : d ∈ Finset.range M) :
      |C d| * Real.cosh (dW d) ≤ (q^d+q^(M-d)+(r^d+r^(M-d)))/2 := by
    have h1 : Real.cosh (dW d) ≤ Real.cosh (γ*(d*δ)) :=
      Real.cosh_le_cosh.mpr ((hW₁ d hd).trans (le_abs_self _))
    have h2 : Real.cosh (dW d) ≤ Real.cosh (γ*((M-d : ℕ)*δ)) :=
      Real.cosh_le_cosh.mpr ((hW₂ d hd).trans (le_abs_self _))
    calc
      _ ≤ (Real.exp (-2*η*(d*δ))+Real.exp (-2*η*((M-d : ℕ)*δ)))*Real.cosh (dW d) :=
        mul_le_mul_of_nonneg_right (hC d hd) (Real.cosh_pos _).le
      _ ≤ Real.exp (-2*η*(d*δ))*Real.cosh (γ*(d*δ))+
            Real.exp (-2*η*((M-d : ℕ)*δ))*Real.cosh (γ*((M-d : ℕ)*δ)) := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
      _ = _ := by rw [exp_cosh_arc η γ δ d,exp_cosh_arc η γ δ (M-d)]; dsimp [q,r]; ring
  have hsum := Finset.sum_le_sum (fun d hd => H d hd)
  have hbulk : (∑ d ∈ Finset.range M, ((q^d+q^(M-d)+(r^d+r^(M-d)))/2)) ≤
      ((1+q)/(1-q)+(1+r)/(1-r))/2 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    simpa only [div_eq_mul_inv,Finset.sum_add_distrib] using
      (mul_le_mul_of_nonneg_right (add_le_add (twoArcGeom_sum q hq.le hq1 M)
        (twoArcGeom_sum r hr.le hr1 M)) (by norm_num : 0 ≤ (2:ℝ)⁻¹))
  calc
    _ ≤ δ*(((1+q)/(1-q)+(1+r)/(1-r))/2) :=
      mul_le_mul_of_nonneg_left (hsum.trans hbulk) hδ.le
    _ = cycleWeightedRow η γ δ := by
      unfold cycleWeightedRow
      have hq' : q = Real.exp (-2*((2*η-γ)*δ/2)) := by dsimp [q]; congr 1; ring
      have hr' : r = Real.exp (-2*((2*η+γ)*δ/2)) := by dsimp [r]; congr 1; ring
      rw [hq',hr',coth_eq_geomRatio _ (div_pos (mul_pos (sub_pos.mpr hlt) hδ) (by norm_num)),
          coth_eq_geomRatio _ (div_pos (mul_pos (by linarith : 0 < 2*η+γ) hδ) (by norm_num))]
      ring


/-- Distribution update for the probability of the + spin through one site transition. -/
noncomputable def binaryStep (v K p : ℝ) :=
  p*spinTransitionPlus v K true +(1-p)*spinTransitionPlus v K false

theorem binaryStep_contract (v K p q : ℝ) (hk : 0 ≤ K) :
    |binaryStep v K p-binaryStep v K q| ≤ Real.tanh K*|p-q| := by
  have H := spinTransitionPlus_sharp_arbitrary_field v K hk
  rw [show binaryStep v K p-binaryStep v K q =
    (spinTransitionPlus v K true-spinTransitionPlus v K false)*(p-q) by unfold binaryStep; ring,
    abs_mul,abs_of_nonneg H.1]
  exact mul_le_mul_of_nonneg_right H.2 (abs_nonneg _)

noncomputable def boundaryPropagate (v : ℕ → ℝ) (K p : ℝ) : ℕ → ℝ
  | 0 => p
  | n+1 => binaryStep (v n) K (boundaryPropagate v K p n)

theorem boundaryPropagate_contract (v : ℕ → ℝ) (K p q : ℝ) (hk : 0 ≤ K) (n : ℕ) :
    |boundaryPropagate v K p n-boundaryPropagate v K q n| ≤ (Real.tanh K)^n * |p-q| := by
  have ht : 0 ≤ Real.tanh K := (spinTransitionPlus_sharp_arbitrary_field 0 K hk).1.trans
    (spinTransitionPlus_sharp_arbitrary_field 0 K hk).2
  induction n with
  | zero => simp [boundaryPropagate]
  | succ n ih =>
    simp only [boundaryPropagate]
    calc
      _ ≤ Real.tanh K*|boundaryPropagate v K p n-boundaryPropagate v K q n| := binaryStep_contract _ _ _ _ hk
      _ ≤ Real.tanh K*((Real.tanh K)^n*|p-q|) := mul_le_mul_of_nonneg_left ih ht
      _ = _ := by rw [pow_succ]; ring


noncomputable def trotterTimeCoupling (u : ℝ) : ℝ :=
    Real.log (Real.cosh u/Real.sinh u)/2

theorem tanh_exp_ratio (x : ℝ) :
    Real.tanh x = (Real.exp (2*x)-1)/(Real.exp (2*x)+1) := by
  rw [Real.tanh_eq_sinh_div_cosh,Real.cosh_eq,Real.sinh_eq,
      show 2*x=x+x by ring,Real.exp_add,Real.exp_neg]
  have hp : 0 < Real.exp x := Real.exp_pos _
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  field_simp

theorem trotterTimeCoupling_exact_contraction (u : ℝ) (hu : 0 < u) :
    0 ≤ trotterTimeCoupling u ∧ Real.tanh (trotterTimeCoupling u)=Real.exp (-2*u) := by
  let q := Real.exp (-2*u)
  have hq := Real.exp_pos (-2*u)
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hqp : 0 < 1-q := by linarith
  have hR : 1 ≤ (1+q)/(1-q) := (le_div_iff₀ hqp).mpr (by linarith)
  have hpos : 0 < (1+q)/(1-q) := zero_lt_one.trans_le hR
  have hK : trotterTimeCoupling u=Real.log ((1+q)/(1-q))/2 := by
    unfold trotterTimeCoupling
    rw [← coth_eq_geomRatio u hu]
  rw [hK]
  refine ⟨div_nonneg (Real.log_nonneg hR) (by norm_num),?_⟩
  rw [tanh_exp_ratio,show 2*(Real.log ((1+q)/(1-q))/2)=Real.log ((1+q)/(1-q)) by ring,
      Real.exp_log hpos]
  change ((1+q)/(1-q)-1)/((1+q)/(1-q)+1)=q
  field_simp
  ring

/-- Connected covariance of two ±1 spins expressed through their two conditional
    plus probabilities, with an intermediate law obtained by changing one boundary. -/
theorem binaryCycleCovariance_bound (p mPlus mMinus mHybrid a b : ℝ)
    (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h₁ : |mPlus-mHybrid| ≤ a) (h₂ : |mHybrid-mMinus| ≤ b) :
    |4*p*(1-p)*(mPlus-mMinus)| ≤ a+b := by
  have hp0 : 0 ≤ 4*p*(1-p) := mul_nonneg (by linarith [hp.1]) (by linarith [hp.2])
  have hp1 : 4*p*(1-p) ≤ 1 := by nlinarith [sq_nonneg (2*p-1)]
  rw [abs_mul,abs_of_nonneg hp0]
  calc
    _ ≤ |mPlus-mMinus| := mul_le_of_le_one_left (abs_nonneg _) hp1
    _ = |(mPlus-mHybrid)+(mHybrid-mMinus)| := by congr 1; ring
    _ ≤ |mPlus-mHybrid|+|mHybrid-mMinus| := abs_add_le _ _
    _ ≤ a+b := add_le_add h₁ h₂

#print axioms trotterTimeCoupling_exact_contraction
#print axioms binaryCycleCovariance_bound
#print axioms boundaryPropagate_contract
#print axioms twoArcWeightedRow_bound
#print axioms spinTransitionPlus_sharp_arbitrary_field
#print axioms cycleWeightedRow_sharpCoercivity
end SignedTFIM
