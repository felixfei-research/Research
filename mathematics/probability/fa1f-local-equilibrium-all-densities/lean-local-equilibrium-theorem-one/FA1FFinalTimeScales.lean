import FA1FLineGoodStateMix
open scoped BigOperators
noncomputable section
namespace FA1FLine

private lemma square_absorb_exp {c r : ℝ} (hc : 0<c) (hr : 0≤r) :
    r^2*Real.exp (-c*r)≤(8/c^2)*Real.exp (-(c/2)*r) := by
  have H := Real.pow_div_factorial_le_exp (c*r/2) (show 0≤c*r/2 by positivity) 2
  norm_num [Nat.factorial] at H
  have G := mul_le_mul_of_nonneg_right H (show 0≤8/c^2 by positivity)
  have J : (c*r/2)^2 / 2 * (8/c^2)=r^2 := by field_simp <;> ring
  rw [J] at G
  have W := mul_le_mul_of_nonneg_right G (Real.exp_nonneg (-c*r))
  refine W.trans_eq ?_
  calc
    _ = (8/c^2)*(Real.exp (c*r/2)*Real.exp (-c*r)) := by ring
    _ = _ := by rw [←Real.exp_add,show c*r/2+ -c*r=-(c/2)*r by ring]

lemma final_clock_factorial {M : ℕ} {δ : ℝ} (hδ : 0≤δ) (h : δ≤denseSeedTime*M) :
    δ^M/(M.factorial:ℝ)≤Real.exp (-(1/4:ℝ)*M) := by
  have hm : (0:ℝ)≤M := Nat.cast_nonneg _
  have H := Real.pow_div_factorial_le_exp (2*δ) (show 0≤2*δ by positivity) M
  rw [mul_pow,mul_div_assoc] at H
  have H2 : δ^M/(M.factorial:ℝ)≤Real.exp (2*δ)/(2:ℝ)^M :=
    (le_div_iff₀ (show 0<(2:ℝ)^M by positivity)).mpr ((mul_comm _ _).le.trans H)
  apply H2.trans
  rw [show (2:ℝ)^M=Real.exp ((M:ℝ)*Real.log 2) by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)],←Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have HL := Real.log_le_sub_one_of_pos (show 0<(2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at HL
  have Hlt : (1/2:ℝ)≤Real.log 2 := by norm_num at HL ⊢; linarith only [HL]
  have HK := mul_le_mul_of_nonneg_left Hlt hm
  have Hs := h.trans (mul_le_mul_of_nonneg_right denseSeedTime_le hm)
  linarith only [HK,Hs]

/-- The two time-scale requirements are compatible: δ=Ar, k=A²,
M=(2r+1)k. The exponentially small Gross defect absorbs the O(M)
initial entropy cost, while finite speed and the finite ring fence hold. -/
theorem actual_final_scale_exponential {q e c C γ : ℝ}
    (hq : 0<q) (hQ : q<1) (he : 0<e) (hc : 0<c) (hC : 0<C) (hγ : 0<γ)
    (supportCard : ℕ) :
    ∃ A : ℕ, 0<A ∧ ∃ d D : ℝ, 0<d ∧ 0<D ∧ ∀ r : ℕ, 1≤r →
      let k := A^2
      let M := ringQuarter r k
      let δ : ℝ := (A:ℝ)*r
      let α := (4+2*((blockWidth r:ℝ)*(-Real.log (min q (1-q)))))/γ
      (r:ℝ)+(e/denseSeedTime)*δ≤M ∧
      4*(supportCard:ℝ)*δ^M/(M.factorial:ℝ) +
        16*(M:ℝ)*δ*(k:ℝ)*(C*Real.exp (-c*r)) +
        2*Real.exp (-γ*δ/2+4*(M:ℝ)*(-Real.log (min q (1-q)))*Real.exp (-2*δ/α)) +
        2*(k:ℝ)*(1-q)^blockWidth r ≤ D*Real.exp (-d*r) := by
  let ell := -Real.log (min q (1-q))
  have hell : 0<ell := neg_pos.mpr
    (Real.log_neg (lt_min hq (by linarith)) ((min_le_left _ _).trans_lt hQ))
  let a := denseSeedTime
  have ha : 0<a := denseSeedTime_pos
  let J := (4+24*ell)/γ
  have hJ : 0<J := by dsimp [J]; positivity
  obtain ⟨A,hA⟩ := exists_nat_gt (1+e/a+1/a+24*J^2*ell/γ)
  have hA₁ : (1:ℝ)≤A := by
    have h₁ : 0≤e/a := by positivity
    have h₂ : 0≤1/a := by positivity
    have h₃ : 0≤24*J^2*ell/γ := by positivity
    linarith only [hA,h₁,h₂,h₃]
  have hApos : (0:ℝ)<A := (by norm_num : (0:ℝ)<1).trans_le hA₁
  let k := A^2
  have hk : (1:ℝ)≤k := by dsimp [k]; push_cast; nlinarith only [hA₁,sq_nonneg ((A:ℝ)-1)]
  have hk0 := (by norm_num : (0:ℝ)<1).trans_le hk
  let d := min (1/4:ℝ) (min (c/2) (min (γ*(A:ℝ)/4) q))
  let D := 4*(supportCard:ℝ)+(48*(k:ℝ)^2*(A:ℝ)*C)*(8/c^2)+2+2*(k:ℝ)
  refine ⟨A,by exact_mod_cast hApos,d,D,lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) hq)),
    by dsimp [D]; positivity,?_⟩
  intro r hr
  dsimp only
  let M := ringQuarter r k
  let δ := (A:ℝ)*r
  let α := (4+2*((blockWidth r:ℝ)*ell))/γ
  have hR : (1:ℝ)≤r := by exact_mod_cast hr
  have hr0 := (by norm_num : (0:ℝ)<1).trans_le hR
  have hδ : 0≤δ := mul_nonneg hApos.le hr0.le
  have M_eq : (M:ℝ)=(2*(r:ℝ)+1)*(k:ℝ) := by simp [M,ringQuarter]
  have Mlow : 2*(k:ℝ)*(r:ℝ)≤M := by rw [M_eq]; nlinarith only [hk0.le]
  have Mup : (M:ℝ)≤3*(k:ℝ)*(r:ℝ) := by
    rw [M_eq]
    nlinarith only [mul_nonneg (show 0≤(r:ℝ)-1 by linarith only [hR]) hk0.le]
  have Mr : (r:ℝ)≤M := by
    nlinarith only [Mlow,mul_nonneg (show 0≤(k:ℝ)-1 by linarith only [hk]) hr0.le,hr0.le]
  have Acone : 1+(e/a)*(A:ℝ)≤2*(k:ℝ) := by
    have R : 0≤(A:ℝ)-1-e/a := by
      have h₂ : 0≤1/a := by positivity
      have h₃ : 0≤24*J^2*ell/γ := by positivity
      linarith only [hA,h₂,h₃]
    dsimp [k]
    push_cast
    nlinarith only [mul_nonneg R hApos.le,hA₁,sq_nonneg ((A:ℝ)-1)]
  have Ctime : δ≤a*M := by
    have R : 1≤a*(A:ℝ) := by
      have Ht : 1/a≤(A:ℝ) := by
        have h₁ : 0≤e/a := by positivity
        have h₃ : 0≤24*J^2*ell/γ := by positivity
        linarith only [hA,h₁,h₃]
      exact ((div_le_iff₀ ha).mp Ht).trans_eq (by ring)
    have M' := mul_le_mul_of_nonneg_left Mlow ha.le
    have J' := mul_le_mul_of_nonneg_right R (show 0≤(A:ℝ)*r by positivity)
    dsimp [k] at M'; push_cast at M'
    dsimp [δ]
    nlinarith only [M',J',hδ]
  refine ⟨?_,?_⟩
  · change (r:ℝ)+(e/a)*δ≤M
    have W := mul_le_mul_of_nonneg_right Acone hr0.le
    dsimp [δ]
    linarith only [W,Mlow]
  have αpos : 0<α := by dsimp [α]; positivity
  have αB : α≤J*r := by
    apply (div_le_iff₀ hγ).mpr
    dsimp [J,α]
    have E : (4+24*ell)/γ*(r:ℝ)*γ=(4+24*ell)*r := by field_simp
    rw [E]
    unfold blockWidth
    push_cast
    nlinarith only [hR,mul_nonneg (show 0≤(r:ℝ)-1 by linarith only [hR]) hell.le]
  have Gross : 4*(M:ℝ)*ell*Real.exp (-2*δ/α)≤γ*δ/4 := by
    let u := 2*(A:ℝ)/J
    have hu : 0<u := by dsimp [u]; positivity
    have R : u≤2*δ/α := by
      apply (le_div_iff₀ αpos).mpr
      have E := mul_le_mul_of_nonneg_left αB hu.le
      dsimp [u,δ] at *
      exact E.trans_eq (by field_simp)
    have R' := Real.exp_le_exp.mpr (neg_le_neg R)
    have H := Real.pow_div_factorial_le_exp u hu.le 2
    norm_num [Nat.factorial] at H
    have Z : Real.exp (-u)≤2/u^2 := by
      rw [Real.exp_neg]
      apply (le_div_iff₀ (sq_pos_of_pos hu)).mpr
      have Z := mul_le_mul_of_nonneg_right H (show 0≤2*(Real.exp u)⁻¹ by positivity)
      have E : Real.exp u*(2*(Real.exp u)⁻¹)=2 := by field_simp
      rw [E] at Z
      linarith only [Z]
    have B := mul_le_mul_of_nonneg_right Mup (show 0≤4*ell*Real.exp (-2*δ/α) by positivity)
    have F := mul_le_mul_of_nonneg_left (R'.trans Z) (show 0≤12*(k:ℝ)*r*ell by positivity)
    have J' : (12*(k:ℝ)*r*ell)*(2/u^2)=6*(r:ℝ)*ell*J^2 := by
      dsimp [u,k]
      push_cast
      field_simp
      <;> ring
    rw [J'] at F
    have T : 24*J^2*ell≤γ*(A:ℝ) := by
      have W : 24*J^2*ell/γ≤(A:ℝ) := by
        have h₁ : 0≤e/a := by positivity
        have h₂ : 0≤1/a := by positivity
        linarith only [hA,h₁,h₂]
      simpa only [mul_comm] using (div_le_iff₀ hγ).mp W
    have G := mul_le_mul_of_nonneg_right T hr0.le
    have EF : -2*δ/α=-(2*δ/α) := by ring
    rw [EF] at B ⊢
    dsimp [δ] at *
    nlinarith only [B,F,G]
  have Finite : 4*(supportCard:ℝ)*δ^M/(M.factorial:ℝ) ≤
      4*(supportCard:ℝ)*Real.exp (-d*r) := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (final_clock_factorial hδ Ctime).trans
    apply Real.exp_le_exp.mpr
    have W := mul_le_mul_of_nonpos_left Mr (show -(1/4:ℝ)≤0 by norm_num)
    exact W.trans (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hr0.le)
  have Clip : 16*(M:ℝ)*δ*(k:ℝ)*(C*Real.exp (-c*r)) ≤
      (48*(k:ℝ)^2*(A:ℝ)*C)*(8/c^2)*Real.exp (-d*r) := by
    have B := mul_le_mul_of_nonneg_right Mup (show 0≤16*δ*(k:ℝ)*(C*Real.exp (-c*r)) by positivity)
    have F := square_absorb_exp hc hr0.le
    have V := mul_le_mul_of_nonneg_left F (show 0≤48*(k:ℝ)^2*(A:ℝ)*C by positivity)
    have hd : d≤c/2 := (min_le_right _ _).trans (min_le_left _ _)
    have R := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) hr0.le)
    have U := mul_le_mul_of_nonneg_left R (show 0≤48*(k:ℝ)^2*(A:ℝ)*C*(8/c^2) by positivity)
    dsimp [δ] at B ⊢
    nlinarith only [B,V,U]
  have Mix : 2*Real.exp (-γ*δ/2+4*(M:ℝ)*ell*Real.exp (-2*δ/α)) ≤ 2*Real.exp (-d*r) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hd : d≤γ*(A:ℝ)/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have W := mul_le_mul_of_nonneg_right (neg_le_neg hd) hr0.le
    dsimp [δ] at *
    linarith only [Gross,W]
  have Cond : 2*(k:ℝ)*(1-q)^blockWidth r ≤ 2*(k:ℝ)*Real.exp (-d*r) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [←Real.exp_log (sub_pos.mpr hQ),←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have L := Real.log_le_sub_one_of_pos (sub_pos.mpr hQ)
    have L' : Real.log (1-q)≤-q := by linarith only [L]
    have B := mul_le_mul_of_nonneg_left L' (show (0:ℝ)≤blockWidth r by positivity)
    have R : (r:ℝ)≤blockWidth r := by unfold blockWidth; push_cast; linarith only [hr0.le]
    have W := mul_le_mul_of_nonpos_right R (neg_nonpos.mpr hq.le)
    have hd : d≤q := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have T := mul_le_mul_of_nonneg_right (neg_le_neg hd) hr0.le
    linarith only [B,W,T]
  change 4*(supportCard:ℝ)*δ^M/(M.factorial:ℝ)+16*(M:ℝ)*δ*(k:ℝ)*(C*Real.exp (-c*r))+
    2*Real.exp (-γ*δ/2+4*(M:ℝ)*ell*Real.exp (-2*δ/α))+2*(k:ℝ)*(1-q)^blockWidth r≤_
  exact (add_le_add (add_le_add (add_le_add Finite Clip) Mix) Cond).trans_eq (by dsimp [D]; ring)

#print axioms actual_final_scale_exponential
end FA1FLine
