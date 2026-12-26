import LondonActualPairMarginal
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]
variable {P:Type*} [Fintype P] [DecidableEq P]

include μ in
theorem actual_london_weighted_finite_orthogonal_square
    (F:P→(S→E)→ℝ)(hF:∀p,MemLp (F p) 2 (Measure.pi (fun _:S=>μ)))
    (T:(S→E)→ℝ)(hT:Measurable T){C:ℝ}(hC:0≤C)(hTB:∀x,|T x|≤C)
    (hOrth:∀p q,p≠q→(∫x:S→E,T x*F p x*F q x ∂Measure.pi (fun _:S=>μ))=0):
    (∫x:S→E,T x*(∑p,F p x)^2 ∂Measure.pi (fun _:S=>μ))=
        ∑p,∫x:S→E,T x*(F p x)^2 ∂Measure.pi (fun _:S=>μ):=by
  let ν:=Measure.pi (fun _:S=>μ)
  have hi:∀p q,Integrable (fun x:S→E=>T x*F p x*F q x) ν:=by
    intro p q
    have h:=actual_london_integrable_bounded_multiplier (fun x=>F p x*F q x) T ((hF p).integrable_mul (hF q)) hT hC hTB
    simpa only [mul_assoc] using h
  have he:(fun x:S→E=>T x*(∑p,F p x)^2)=fun x=>∑p,∑q,T x*F p x*F q x:=by
    funext x
    rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    simp_rw [Finset.mul_sum,mul_assoc]
  rw [he,integral_finset_sum _ (fun p _=>integrable_finset_sum _ (fun q _=>hi p q))]
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_finset_sum _ (fun q _=>hi p q),Finset.sum_eq_single p]
  · simp [pow_two,mul_assoc,ν]
  · intro q _ hqp; exact hOrth p q (Ne.symm hqp)
  · simp

def londonPairRealMarginal (ψ:E→E→ℝ)(i j k:S)(x:E):ℝ:=
  if k=i then ∫z:E,(ψ x z)^2 ∂μ
  else if k=j then ∫z:E,(ψ z x)^2 ∂μ
  else 0

include μ in
/-- The actual two-site square-density marginal has its pair mass,
integrability and exact parity; all tested expectations equal true
pair integrals by Bochner Fubini. -/
theorem actual_london_pair_real_marginal
    (ψ:E→E→ℝ)(hψ:MemLp (fun p:E×E=>ψ p.1 p.2) 2 (μ.prod μ))
    (hL:∀x z,ψ (-x) z= -ψ x z)(hR:∀x z,ψ x (-z)= -ψ x z)
    (i j k:S)(hk:k=i∨k=j):
    Integrable (londonPairRealMarginal μ ψ i j k) μ ∧
    (∫x:E,londonPairRealMarginal μ ψ i j k x ∂μ)=∫p:E×E,(ψ p.1 p.2)^2 ∂μ.prod μ ∧
    (∀x:E,0≤londonPairRealMarginal μ ψ i j k x) ∧
    (∀x:E,londonPairRealMarginal μ ψ i j k (-x)=londonPairRealMarginal μ ψ i j k x) ∧
    ∀(T:E→ℝ)(hT:Measurable T){C:ℝ},0≤C→(∀x,|T x|≤C)→
       (∫x:E,T x*londonPairRealMarginal μ ψ i j k x ∂μ)=londonPairMarginalTest μ ψ i j k T:=by
  have hI:=hψ.integrable_sq
  by_cases hki:k=i
  · unfold londonPairRealMarginal londonPairMarginalTest
    simp only [if_pos hki]
    refine ⟨hI.integral_prod_left, (integral_prod _ hI).symm,?_,?_,?_⟩
    · intro x; exact integral_nonneg (fun z=>sq_nonneg _)
    · intro x
      simp_rw [hL,neg_sq]
    · intro T hT C hC hB
      have HI:=actual_london_integrable_bounded_multiplier (fun p:E×E=>(ψ p.1 p.2)^2)
        (fun p:E×E=>T p.1) hI (hT.comp measurable_fst) hC (fun p=>hB p.1)
      rw [integral_prod _ HI]
      simp_rw [integral_const_mul]
  · have hkj:k=j:=hk.resolve_left hki
    unfold londonPairRealMarginal londonPairMarginalTest
    simp only [if_neg hki,if_pos hkj]
    refine ⟨hI.integral_prod_right,(integral_prod_symm _ hI).symm,?_,?_,?_⟩
    · intro x; exact integral_nonneg (fun z=>sq_nonneg _)
    · intro x; simp_rw [hR,neg_sq]
    · intro T hT C hC hB
      have HI:=actual_london_integrable_bounded_multiplier (fun p:E×E=>(ψ p.1 p.2)^2)
        (fun p:E×E=>T p.2) hI (hT.comp measurable_snd) hC (fun p=>hB p.2)
      rw [integral_prod_symm _ HI]
      simp_rw [integral_const_mul]

def londonCorrelatedSignedMarginal
    (φ:S→E→ℝ)(ψ:P→E→E→ℝ)(a b:P→S)(r:S→S→ℝ)(k:S)(x:E):ℝ:=
  (∑p,if k=a p∨k=b p then
     ((r (a p) (b p))^6)⁻¹*
       (londonPairRealMarginal μ (ψ p) (a p) (b p) k x-
        (∫z:E×E,(ψ p z.1 z.2)^2 ∂μ.prod μ)*(φ k x)^2)
     else 0)/(1+londonGroupPairBudget μ ψ a b r)

include μ in
/-- The normalized actual correlated group wave has exactly the
signed even one-site marginal correction displayed in the manuscript.
All off-diagonal contributions vanish from actual odd/odd parity.
Equality is verified against every bounded measurable site observable. -/
theorem actual_london_correlated_signed_marginal
    (φ:S→E→ℝ)(hφ:∀i,MemLp (φ i) 2 μ)(hNorm:∀i,(∫x:E,(φ i x)^2 ∂μ)=1)
    (he:∀i x,φ i (-x)=φ i x)
    (ψ:P→E→E→ℝ)(hψ:∀p,MemLp (fun z:E×E=>ψ p z.1 z.2) 2 (μ.prod μ))
    (hL:∀p x z,ψ p (-x) z= -ψ p x z)(hR:∀p x z,ψ p x (-z)= -ψ p x z)
    (a b:P→S)(hpair:∀p,a p≠b p)(hDistinct:∀p q,p≠q→({a p,b p}:Finset S)≠{a q,b q})
    (r:S→S→ℝ)(k:S):
    Integrable (londonCorrelatedSignedMarginal μ φ ψ a b r k) μ ∧
    (∫x:E,londonCorrelatedSignedMarginal μ φ ψ a b r k x ∂μ)=0 ∧
    (∀x:E,londonCorrelatedSignedMarginal μ φ ψ a b r k (-x)=londonCorrelatedSignedMarginal μ φ ψ a b r k x) ∧
    ∀(T:E→ℝ)(hT:Measurable T){C:ℝ},0≤C→(∀x,|T x|≤C)→
       (∫x:S→E,T (x k)*(londonCorrelatedGroupTrial μ φ ψ a b r x)^2 ∂Measure.pi (fun _:S=>μ))-
       (∫x:E,T x*(φ k x)^2 ∂μ)=
       ∫x:E,T x*londonCorrelatedSignedMarginal μ φ ψ a b r k x ∂μ:=by
  classical
  let ν:=Measure.pi (fun _:S=>μ)
  let Φ:=londonGroundProduct φ
  let X:=fun p=>londonPairOrbitalProduct φ (ψ p) (a p) (b p)
  let c:=fun p=>((r (a p) (b p))^3)⁻¹
  let d:=fun p=>((r (a p) (b p))^6)⁻¹
  let N:=fun p=>∫z:E×E,(ψ p z.1 z.2)^2 ∂μ.prod μ
  let F:=fun p x=>c p*X p x
  let Ξ:=londonPairExcitation φ ψ a b r
  let B:=londonGroupPairBudget μ ψ a b r
  let M:=fun p=>londonPairRealMarginal μ (ψ p) (a p) (b p) k
  let I:=Finset.univ.filter (fun p=>k=a p∨k=b p)
  let Z:=fun p x=>d p*(M p x-N p*(φ k x)^2)
  let τ:=londonCorrelatedSignedMarginal μ φ ψ a b r k
  have hB:0≤B:=Finset.sum_nonneg (fun p _=>mul_nonneg (by positivity) (integral_nonneg (fun z=>sq_nonneg _)))
  have hBp:0<1+B:=by linarith
  have hM:=fun p hp=>actual_london_pair_real_marginal μ (ψ p) (hψ p) (hL p) (hR p) (a p) (b p) k hp
  have hZ:∀p∈I,Integrable (Z p) μ:=by
    intro p hp
    exact ((hM p (Finset.mem_filter.mp hp).2).1.sub ((hφ k).integrable_sq.const_mul (N p))).const_mul (d p)
  have hZ0:∀p∈I,(∫x,Z p x ∂μ)=0:=by
    intro p hp
    have H:Integrable (fun x:E=>N p*(φ k x)^2) μ:=(hφ k).integrable_sq.const_mul _
    unfold Z
    rw [integral_const_mul,integral_sub (hM p (Finset.mem_filter.mp hp).2).1 H,
      (hM p (Finset.mem_filter.mp hp).2).2.1,integral_const_mul,hNorm,mul_one]
    change d p*(N p-N p)=0
    ring
  have hZeven:∀p∈I,∀x,Z p (-x)=Z p x:=by
    intro p hp x
    unfold Z
    have hMe:M p (-x)=M p x:=(hM p (Finset.mem_filter.mp hp).2).2.2.2.1 x
    rw [hMe,he]
  have hτEq:τ=fun x:E=>(∑p∈I,Z p x)*(1+B)⁻¹:=by
    funext x
    unfold τ londonCorrelatedSignedMarginal
    rw [div_eq_mul_inv]
    change (∑p,(if k=a p∨k=b p then Z p x else 0))*(1+B)⁻¹=_
    rw [←Finset.sum_filter]
  have hτI:Integrable τ μ:=by rw [hτEq]; exact (integrable_finset_sum I hZ).mul_const _
  refine ⟨hτI,?_,?_,?_⟩
  · change (∫x:E,τ x ∂μ)=0
    rw [hτEq,integral_mul_const,integral_finset_sum I hZ]
    rw [Finset.sum_eq_zero hZ0,zero_mul]
  · intro x
    change τ (-x)=τ x
    rw [hτEq]
    change (∑p∈I,Z p (-x))*(1+B)⁻¹=(∑p∈I,Z p x)*(1+B)⁻¹
    apply congrArg (fun u:ℝ=>u*(1+B)⁻¹)
    apply Finset.sum_congr rfl
    intro p hp; exact hZeven p hp x
  · intro T hT C hC hTB
    let T' :=fun x:S→E=>T (x k)
    have hT':Measurable T':=hT.comp (measurable_pi_apply k)
    have hTB':∀x,|T' x|≤C:=fun x=>hTB (x k)
    let D:=∫z:E,T z*(φ k z)^2 ∂μ
    let J:=fun p=>londonPairMarginalTest μ (ψ p) (a p) (b p) k T
    let Δ:=∑p∈I,d p*(J p-N p*D)
    have hc:∀p,(c p)^2=d p:=by intro p; unfold c d; rw [inv_pow,←pow_mul]
    have hΦ:=actual_london_ground_product_norm μ φ hφ hNorm
    have hX:=fun p=>actual_london_pair_product_norm μ φ hφ hNorm (ψ p) (hψ p) (a p) (b p) (hpair p)
    have hF:∀p,MemLp (F p) 2 ν:=fun p=>(hX p).1.const_mul _
    have hΞ:MemLp Ξ 2 ν:=memLp_finset_sum _ (fun p _=>hF p)
    have hΦT:(∫x:S→E,T' x*(Φ x)^2 ∂ν)=D:=(actual_london_ground_single_site_expectation μ φ hφ hNorm k T hT hC hTB).2
    have hOrth:∀p q,p≠q→(∫x:S→E,T' x*F p x*F q x ∂ν)=0:=by
      intro p q hpq
      have hEq:(fun x:S→E=>T' x*F p x*F q x)=fun x=>(c p*c q)*(T (x k)*X p x*X q x):=by funext x; unfold F T'; ring
      rw [hEq,integral_const_mul,actual_london_cross_pair_single_site_vanish μ φ he (ψ p) (ψ q) (hL p) (hR p) (hL q) (hR q) _ _ _ _ k (hpair p) (hpair q) (hDistinct p q hpq) T,mul_zero]
    have hΞT:(∫x:S→E,T' x*(Ξ x)^2 ∂ν)=B*D+Δ:=by
      have H:=actual_london_weighted_finite_orthogonal_square μ F hF T' hT' hC hTB' hOrth
      change (∫x:S→E,T' x*(∑p,F p x)^2 ∂ν)=_
      rw [H]
      have hEach:∀p,(∫x:S→E,T' x*(F p x)^2 ∂ν)=d p*(if k=a p∨k=b p then J p else N p*D):=by
        intro p
        have hEq:(fun x:S→E=>T' x*(F p x)^2)=fun x=>d p*(T' x*(X p x)^2):=by
          funext x; unfold F; rw [mul_pow,hc]; ring
        rw [hEq,integral_const_mul]
        rw [(actual_london_pair_single_site_expectation μ φ hφ hNorm (ψ p) (hψ p) (a p) (b p) k (hpair p) T hT hC hTB).2]
      have hEach2:∀p,d p*(if k=a p∨k=b p then J p else N p*D)=
        d p*N p*D+(if k=a p∨k=b p then d p*(J p-N p*D) else 0):=by
        intro p; split_ifs <;> ring
      calc
        _=∑p,d p*(if k=a p∨k=b p then J p else N p*D):=Finset.sum_congr rfl (fun p _=>hEach p)
        _=∑p,(d p*N p*D+(if k=a p∨k=b p then d p*(J p-N p*D) else 0)):=Finset.sum_congr rfl (fun p _=>hEach2 p)
        _=_:=by rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_filter]; rfl
    have hCross:(∫x:S→E,T' x*Φ x*Ξ x ∂ν)=0:=by
      have hEach:∀p,(∫x:S→E,T' x*Φ x*F p x ∂ν)=0:=by
        intro p
        have hEq:(fun x:S→E=>T' x*Φ x*F p x)=fun x=>c p*(T (x k)*Φ x*X p x):=by funext x; unfold F T'; ring
        rw [hEq,integral_const_mul,actual_london_ground_pair_single_site_vanish μ φ he (ψ p) (hL p) (hR p) _ _ k (hpair p) T,mul_zero]
      have hI:∀p,Integrable (fun x:S→E=>T' x*Φ x*F p x) ν:=by
        intro p
        have H:=actual_london_integrable_bounded_multiplier (fun x=>Φ x*F p x) T' (hΦ.1.integrable_mul (hF p)) hT' hC hTB'
        simpa only [mul_assoc] using H
      have hEq:(fun x:S→E=>T' x*Φ x*Ξ x)=fun x=>∑p,T' x*Φ x*F p x:=by funext x; unfold Ξ londonPairExcitation F X c; rw [Finset.mul_sum]
      rw [hEq,integral_finset_sum _ (fun p _=>hI p)]
      simp [hEach]
    have hTrialT:(∫x:S→E,T' x*(londonCorrelatedGroupTrial μ φ ψ a b r x)^2 ∂ν)=(D+B*D+Δ)/(1+B):=by
      have hEq:(fun x:S→E=>T' x*(londonCorrelatedGroupTrial μ φ ψ a b r x)^2)=
        fun x=>(T' x*(Φ x)^2 + T' x*(Ξ x)^2-2*(T' x*Φ x*Ξ x))*(1+B)⁻¹:=by
        funext x
        change T' x*((Φ x-Ξ x)/Real.sqrt (1+B))^2=_
        rw [div_pow,Real.sq_sqrt hBp.le,div_eq_mul_inv]
        ring
      have hI1:=actual_london_integrable_bounded_multiplier (fun x=>Φ x^2) T' hΦ.1.integrable_sq hT' hC hTB'
      have hI2:=actual_london_integrable_bounded_multiplier (fun x=>Ξ x^2) T' hΞ.integrable_sq hT' hC hTB'
      have hPr:Integrable (fun x:S→E=>T' x*Φ x*Ξ x) ν:=by
        have H:=actual_london_integrable_bounded_multiplier (fun x=>Φ x*Ξ x) T' (hΦ.1.integrable_mul hΞ) hT' hC hTB'
        simpa only [mul_assoc] using H
      have hI3:Integrable (fun x:S→E=>2*(T' x*Φ x*Ξ x)) ν:=hPr.const_mul 2
      have hI12:Integrable (fun x:S→E=>T' x*(Φ x)^2+T' x*(Ξ x)^2) ν:=hI1.add hI2
      rw [hEq,integral_mul_const,integral_sub hI12 hI3,integral_add hI1 hI2,hΦT,hΞT,integral_const_mul,hCross]
      ring
    have hTauT:(∫x:E,T x*τ x ∂μ)=Δ/(1+B):=by
      have hEq:(fun x:E=>T x*τ x)=fun x=>(∑p∈I,T x*Z p x)*(1+B)⁻¹:=by
        funext x
        rw [hτEq]
        change T x*((∑p∈I,Z p x)*(1+B)⁻¹)=_
        rw [←mul_assoc,Finset.mul_sum]
      have hZI:∀p∈I,Integrable (fun x:E=>T x*Z p x) μ:=fun p hp=>actual_london_integrable_bounded_multiplier (Z p) T (hZ p hp) hT hC hTB
      rw [hEq,integral_mul_const,integral_finset_sum I hZI]
      have hh:∀p∈I,(∫x:E,T x*Z p x ∂μ)=d p*(J p-N p*D):=by
        intro p hp
        have hMP:=hM p (Finset.mem_filter.mp hp).2
        have hTM:=actual_london_integrable_bounded_multiplier (M p) T hMP.1 hT hC hTB
        have hTF:=actual_london_integrable_bounded_multiplier (fun x:E=>(φ k x)^2) T (hφ k).integrable_sq hT hC hTB
        have hI:Integrable (fun x:E=>N p*(T x*(φ k x)^2)) μ:=hTF.const_mul _
        have hEq:(fun x:E=>T x*Z p x)=fun x=>d p*(T x*M p x-N p*(T x*(φ k x)^2)):=by funext x; unfold Z; ring
        rw [hEq,integral_const_mul,integral_sub hTM hI,integral_const_mul,(hMP.2.2.2.2 T hT hC hTB)]
      rw [Finset.sum_congr rfl hh]
      rfl
    change (∫x:S→E,T' x*(londonCorrelatedGroupTrial μ φ ψ a b r x)^2 ∂ν)-D=∫x:E,T x*τ x ∂μ
    rw [hTrialT,hTauT]
    field_simp [hBp.ne']
    <;> ring

#print axioms actual_london_pair_real_marginal
#print axioms actual_london_correlated_signed_marginal
end
end LondonLower
