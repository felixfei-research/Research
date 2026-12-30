import IwaniecActualHodgeDegreeSubspaces
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set Complex Real Topology
open scoped ENNReal SchwartzMap
namespace IwaniecMartin
variable (m:ℕ)
local notation "I" => Fin (m+2)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local notation "S" => 𝓢(V,W)
variable (p:ℝ) (hp:1<p) (r:ℝ≥0∞) [Fact (1≤r)]
local notation "L" => Lp W r (volume:Measure V)

def actualHodgeSharpConstant (p:ℝ):ℝ:=max (p-1) (1/(p-1))

theorem actual_Hodge_above_constant (p:ℝ) (hp:2<p) : actualHodgeSharpConstant p=p-1 := by
  apply max_eq_left
  apply (div_le_iff₀ (by linarith)).2
  nlinarith

theorem actual_Hodge_below_constant (p:ℝ) (hp:1<p) (hp2:p<2) : actualHodgeSharpConstant p=p.conjExponent-1 := by
  have h:(p-1)<1:=by linarith
  have h0:0<p-1:=by linarith
  rw [actualHodgeSharpConstant,max_eq_right ((le_div_iff₀ h0).2 (by nlinarith)),Real.conjExponent]
  field_simp
  ring

theorem actual_Hodge_conjugate_above_two (p:ℝ) (hp:1<p) (hp2:p<2) : 2<p.conjExponent := by
  rw [Real.conjExponent]
  apply (lt_div_iff₀ (by linarith)).2
  linarith

include hp in
theorem actual_Hodge_all_exponent_operator_exists (hr:r=ENNReal.ofReal p) :
    ∃ T:L→L[ℂ]L,ActualHodgeAgreement r T ∧ ‖T‖=actualHodgeSharpConstant p ∧
      ∀ k:ℕ,k≤m→∀ C:ℝ,0≤C→C<actualHodgeSharpConstant p→
        ∃ f:L,f∈actualRealDegreeLp r (k+1) ∧ 0<‖f‖ ∧ C*‖f‖<‖T f‖ := by
  by_cases hr2:r=2
  · have hp2:p=2 := (ENNReal.ofReal_eq_ofReal_iff (by linarith) (by norm_num)).mp (hr.symm.trans (hr2.trans (by norm_num)))
    subst p
    subst r
    let T:(Lp W 2 (volume:Measure V))→L[ℂ]Lp W 2 (volume:Measure V):=
      (actualHodgeL2 (n:=m+1)).toLinearIsometry.toContinuousLinearMap
    obtain ⟨f,_,hf⟩:=actual_real_degree_Lp_nonzero (n:=m+1) 2 0 (by omega)
    letI:Nontrivial (Lp W 2 (volume:Measure V)):=nontrivial_of_ne f 0 (norm_pos_iff.mp hf)
    have hN:‖T‖=1:=(actualHodgeL2 (n:=m+1)).toLinearIsometry.norm_toContinuousLinearMap
    refine ⟨T,fun _=>Filter.EventuallyEq.rfl,?_ ,?_⟩
    · rw [hN,actualHodgeSharpConstant];norm_num
    · intro k hk C hC0 hC
      obtain ⟨g,hg,hgpos⟩:=actual_real_degree_Lp_nonzero (n:=m+1) 2 (k+1) (by omega)
      refine ⟨g,hg,hgpos,?_⟩
      change C*‖g‖<‖actualHodgeL2 g‖
      rw [LinearIsometryEquiv.norm_map]
      have hC1:C<1:=by norm_num [actualHodgeSharpConstant] at hC ⊢;exact hC
      exact (mul_lt_mul_of_pos_right hC1 hgpos).trans_eq (one_mul _)
  · subst r
    have hne:p≠2:=by intro he; apply hr2;rw [he];norm_num
    by_cases hP:2<p
    · let T:=actualHodgeLpUpper (n:=m+1) p hP
      refine ⟨T,fun f=>actual_Hodge_Lp_schwartz_agreement p hP f,?_ ,?_⟩
      · rw [actual_Hodge_above_constant p hP]
        exact actual_Hodge_Lp_sharp_above_two m p hP
      · intro k hk C hC0 hC
        rw [actual_Hodge_above_constant p hP] at hC
        obtain ⟨f,g,hf,hg,_,_,_,_,_,_,_,_,hfr,_,hfd,_,hT,hNZ,hRat⟩:=
          actual_Hodge_Lp_real_compact_degree_lower_witness m p hP k hk C hC
        refine ⟨hf.toLp f,?_,hNZ,?_⟩
        · rw [actual_real_degree_Lp_mem_iff]
          constructor
          · filter_upwards [hf.coeFn_toLp] with x hx
            rw [hx];exact hfd x
          · filter_upwards [hf.coeFn_toLp] with x hx
            rw [hx];exact hfr x
        · change _<‖actualHodgeLpUpper p hP (hf.toLp f)‖
          rwa [hT]
    · have hp2:p<2:=lt_of_le_of_ne (le_of_not_gt hP) hne
      let q:=p.conjExponent
      have hpq:p.HolderConjugate q:=Real.HolderConjugate.conjExponent hp
      have hq:2<q:=actual_Hodge_conjugate_above_two p hp hp2
      letI:Fact (1≤ENNReal.ofReal q):=⟨by apply ENNReal.one_le_ofReal.mpr; linarith⟩
      let T:=actualHodgeLpBelow (n:=m+1) p q hpq hq
      refine ⟨T,fun f=>actual_Hodge_Lp_below_Schwartz_ae p q hpq hq f,?_ ,?_⟩
      · rw [actual_Hodge_below_constant p hp hp2]
        exact actual_Hodge_Lp_below_sharp m p q hpq hq
      · intro k hk C hC0 hC
        rw [actual_Hodge_below_constant p hp hp2] at hC
        obtain ⟨f,hf,_,_,_,hfr,hfd,hNZ,hRat⟩:=
          actual_Hodge_Lp_below_real_degree_lower m p q hpq hq k hk C hC0 hC
        refine ⟨hf.toLp f,?_,hNZ,hRat⟩
        rw [actual_real_degree_Lp_mem_iff]
        constructor
        · filter_upwards [hf.coeFn_toLp] with x hx
          rw [hx];exact hfd x
        · filter_upwards [hf.coeFn_toLp] with x hx
          rw [hx];exact hfr x

#print axioms IwaniecMartin.actual_Hodge_above_constant
#print axioms IwaniecMartin.actual_Hodge_below_constant
#print axioms IwaniecMartin.actual_Hodge_conjugate_above_two
#print axioms IwaniecMartin.actual_Hodge_all_exponent_operator_exists
end IwaniecMartin
