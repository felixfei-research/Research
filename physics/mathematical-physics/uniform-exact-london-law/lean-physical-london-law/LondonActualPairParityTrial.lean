import LondonActualPairOrbitalProducts
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]

def londonSiteReflection (i:S):(S→E)≃ᵐ(S→E):=
  MeasurableEquiv.piCongrRight (fun j:S=>if j=i then MeasurableEquiv.neg E else MeasurableEquiv.refl E)

theorem actual_london_site_reflection_apply (i j:S)(x:S→E):
    londonSiteReflection i x j=if j=i then -x j else x j:=by
  change ((if j=i then MeasurableEquiv.neg E else MeasurableEquiv.refl E) (x j))=_
  split_ifs <;> rfl

include μ in
theorem actual_london_site_reflection_preserves (i:S):
    MeasurePreserving (londonSiteReflection (E:=E) i) (Measure.pi (fun _:S=>μ)) (Measure.pi (fun _:S=>μ)):=by
  let f:=fun j:S=>fun x:E=>if j=i then -x else x
  have hF:∀j:S,MeasurePreserving (f j) μ μ:=by
    intro j
    by_cases h:j=i
    · have he:f j=Neg.neg:=by funext x; simp [f,h]
      rw [he]; exact Measure.measurePreserving_neg μ
    · have he:f j=id:=by funext x; simp [f,h]
      rw [he]; exact MeasurePreserving.id μ
  have hP:=measurePreserving_pi (fun _:S=>μ) (fun _:S=>μ) hF
  have he:(fun x:S→E=>fun j=>f j (x j))=londonSiteReflection i:=by
    funext x j
    exact (actual_london_site_reflection_apply i j x).symm
  rwa [he] at hP

include μ in
/-- Genuine coordinate reflection under the physical product law implies
zero integral of a function odd in that coordinate. -/
theorem actual_london_site_odd_integral (i:S)(F:(S→E)→ℝ)
    (hF:∀x,F (londonSiteReflection i x)= -F x):
    (∫x:S→E,F x ∂Measure.pi (fun _:S=>μ))=0:=by
  have H:=(actual_london_site_reflection_preserves μ i).integral_comp' F
  simp_rw [hF] at H
  rw [integral_neg] at H
  linarith

theorem actual_london_ground_reflection (φ:S→E→ℝ)
    (he:∀i x,φ i (-x)=φ i x)(k:S)(x:S→E):
    londonGroundProduct φ (londonSiteReflection k x)=londonGroundProduct φ x:=by
  unfold londonGroundProduct
  apply Finset.prod_congr rfl
  intro i _
  rw [actual_london_site_reflection_apply]
  split_ifs <;> [exact he _ _;rfl]

theorem actual_london_pair_reflection (φ:S→E→ℝ)(he:∀i x,φ i (-x)=φ i x)
    (ψ:E→E→ℝ)(hLeft:∀x z,ψ (-x) z= -ψ x z)(hRight:∀x z,ψ x (-z)= -ψ x z)
    (i j k:S)(hij:i≠j)(x:S→E):
    londonPairOrbitalProduct φ ψ i j (londonSiteReflection k x)=
      if i=k∨j=k then -londonPairOrbitalProduct φ ψ i j x else londonPairOrbitalProduct φ ψ i j x:=by
  unfold londonPairOrbitalProduct
  have H:(∏l∈(Finset.univ.erase i).erase j,φ l (londonSiteReflection k x l))=
    ∏l∈(Finset.univ.erase i).erase j,φ l (x l):=by
      apply Finset.prod_congr rfl
      intro l _
      rw [actual_london_site_reflection_apply]
      split_ifs <;> [exact he _ _;rfl]
  rw [H,actual_london_site_reflection_apply,actual_london_site_reflection_apply]
  by_cases hki:i=k
  · have hkj:j≠k:=by intro h; exact hij (hki.trans h.symm)
    rw [if_pos hki,if_neg hkj,if_pos (Or.inl hki),hLeft,neg_mul]
  · by_cases hkj:j=k
    · rw [if_neg hki,if_pos hkj,if_pos (Or.inr hkj),hRight,neg_mul]
    · rw [if_neg hki,if_neg hkj,if_neg (not_or.mpr ⟨hki,hkj⟩)]

include μ in
/-- Exact vanishing of the unexcited/excited overlap and of every
nonmatching neutral-pair interaction cross term. The interaction can
be the true Coulomb mixed difference, since only the two interacting
coordinates enter it. -/
theorem actual_london_ground_pair_interaction_selection
    (φ:S→E→ℝ)(he:∀i x,φ i (-x)=φ i x)
    (ψ:E→E→ℝ)(hLeft:∀x z,ψ (-x) z= -ψ x z)(hRight:∀x z,ψ x (-z)= -ψ x z)
    (i j:S)(hij:i≠j):
    (∫x:S→E,londonGroundProduct φ x*londonPairOrbitalProduct φ ψ i j x ∂Measure.pi (fun _:S=>μ))=0 ∧
    ∀(a b:S)(V:E→E→ℝ), (∃k:S,(i=k∨j=k) ∧ a≠k ∧ b≠k)→
    (∫x:S→E,londonGroundProduct φ x*londonPairOrbitalProduct φ ψ i j x*V (x a) (x b) ∂Measure.pi (fun _:S=>μ))=0:=by
  constructor
  · apply actual_london_site_odd_integral μ i
    intro x
    rw [actual_london_ground_reflection φ he,actual_london_pair_reflection φ he ψ hLeft hRight i j i hij,if_pos (Or.inl rfl),mul_neg]
  · intro a b V H
    obtain ⟨k,hk,ha,hb⟩:=H
    apply actual_london_site_odd_integral μ k
    intro x
    rw [actual_london_ground_reflection φ he,actual_london_pair_reflection φ he ψ hLeft hRight i j k hij,if_pos hk,
      actual_london_site_reflection_apply,actual_london_site_reflection_apply,if_neg ha,if_neg hb,mul_neg,neg_mul]

include μ in
theorem actual_london_distinct_pair_overlap
    (φ:S→E→ℝ)(he:∀i x,φ i (-x)=φ i x)
    (ψ η:E→E→ℝ)(hψL:∀x z,ψ (-x) z= -ψ x z)(hψR:∀x z,ψ x (-z)= -ψ x z)
    (hηL:∀x z,η (-x) z= -η x z)(hηR:∀x z,η x (-z)= -η x z)
    (i j a b:S)(hij:i≠j)(hab:a≠b)(hd:({i,j}:Finset S)≠{a,b}):
    (∫x:S→E,londonPairOrbitalProduct φ ψ i j x*londonPairOrbitalProduct φ η a b x ∂Measure.pi (fun _:S=>μ))=0:=by
  classical
  have H:∃k:S,((i=k∨j=k)∧a≠k∧b≠k)∨((a=k∨b=k)∧i≠k∧j≠k):=by
    by_contra HH
    push_neg at HH
    apply hd
    ext k
    simp only [Finset.mem_insert,Finset.mem_singleton]
    have h:=HH k
    tauto
  obtain ⟨k,Hk⟩:=H
  apply actual_london_site_odd_integral μ k
  intro x
  rw [actual_london_pair_reflection φ he ψ hψL hψR i j k hij,actual_london_pair_reflection φ he η hηL hηR a b k hab]
  rcases Hk with ⟨h,ha,hb⟩|⟨h,hi,hj⟩
  · rw [if_pos h,if_neg (not_or.mpr ⟨ha,hb⟩),neg_mul]
  · rw [if_neg (not_or.mpr ⟨hi,hj⟩),if_pos h,mul_neg]

variable {P:Type*} [Fintype P] [DecidableEq P]

include μ in
/-- Finite orthogonal square-integrable physical waves: exact norm
of their finite sum, proved by integrability and actual double sum. -/
theorem actual_london_finite_orthogonal_square_norm
    (F:P→(S→E)→ℝ)(hF:∀p,MemLp (F p) 2 (Measure.pi (fun _:S=>μ)))
    (hOrth:∀p q,p≠q→(∫x:S→E,F p x*F q x ∂Measure.pi (fun _:S=>μ))=0):
    (∫x:S→E,(∑p,F p x)^2 ∂Measure.pi (fun _:S=>μ))=
        ∑p,∫x:S→E,(F p x)^2 ∂Measure.pi (fun _:S=>μ):=by
  let ν:=Measure.pi (fun _:S=>μ)
  have hi:∀p q,Integrable (fun x:S→E=>F p x*F q x) ν:=
    fun p q=>(hF p).integrable_mul (hF q)
  have he:(fun x:S→E=>(∑p,F p x)^2)=fun x=>∑p,∑q,F p x*F q x:=by
    funext x
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [he,integral_finset_sum _ (fun p _=>integrable_finset_sum _ (fun q _=>hi p q))]
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_finset_sum _ (fun q _=>hi p q)]
  rw [Finset.sum_eq_single p]
  · simp [pow_two,ν]
  · intro q _ hqp; exact hOrth p q (Ne.symm hqp)
  · simp

def londonPairExcitation (φ:S→E→ℝ)(ψ:P→E→E→ℝ)(a b:P→S)(r:S→S→ℝ)(x:S→E):ℝ:=
  ∑p,((r (a p) (b p))^3)⁻¹*londonPairOrbitalProduct φ (ψ p) (a p) (b p) x

def londonGroupPairBudget (ψ:P→E→E→ℝ)(a b:P→S)(r:S→S→ℝ):ℝ:=
  ∑p,((r (a p) (b p))^6)⁻¹*(∫z:E×E,(ψ p z.1 z.2)^2 ∂μ.prod μ)

def londonCorrelatedGroupTrial (φ:S→E→ℝ)(ψ:P→E→E→ℝ)(a b:P→S)(r:S→S→ℝ)(x:S→E):ℝ:=
  (londonGroundProduct φ x-londonPairExcitation φ ψ a b r x) /
    Real.sqrt (1+londonGroupPairBudget μ ψ a b r)

include μ in
/-- The actual London correlated trial exists in the genuine N-site
L² space and has unit norm. Every actual two-site excitation has
the pair-only norm; all distinct pair terms and ground/excited
cross terms vanish by actual coordinate parity. -/
theorem actual_london_normalized_correlated_group_trial
    (φ:S→E→ℝ)(hφ:∀i,MemLp (φ i) 2 μ)(hNorm:∀i,(∫x:E,(φ i x)^2 ∂μ)=1)
    (he:∀i x,φ i (-x)=φ i x)
    (ψ:P→E→E→ℝ)(hψ:∀p,MemLp (fun z:E×E=>ψ p z.1 z.2) 2 (μ.prod μ))
    (hL:∀p x z,ψ p (-x) z= -ψ p x z)(hR:∀p x z,ψ p x (-z)= -ψ p x z)
    (a b:P→S)(hpair:∀p,a p≠b p)(hDistinct:∀p q,p≠q→({a p,b p}:Finset S)≠{a q,b q})
    (r:S→S→ℝ):
    MemLp (londonCorrelatedGroupTrial μ φ ψ a b r) 2 (Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→E,(londonPairExcitation φ ψ a b r x)^2 ∂Measure.pi (fun _:S=>μ))=londonGroupPairBudget μ ψ a b r ∧
    (∫x:S→E,londonGroundProduct φ x*londonPairExcitation φ ψ a b r x ∂Measure.pi (fun _:S=>μ))=0 ∧
    (∫x:S→E,(londonCorrelatedGroupTrial μ φ ψ a b r x)^2 ∂Measure.pi (fun _:S=>μ))=1:=by
  classical
  let ν:=Measure.pi (fun _:S=>μ)
  let Φ:=londonGroundProduct φ
  let X:=fun p=>londonPairOrbitalProduct φ (ψ p) (a p) (b p)
  let c:=fun p=>((r (a p) (b p))^3)⁻¹
  let F:=fun p x=>c p*X p x
  let Ξ:=londonPairExcitation φ ψ a b r
  let B:=londonGroupPairBudget μ ψ a b r
  have hΦ:=actual_london_ground_product_norm μ φ hφ hNorm
  have hX:=fun p=>actual_london_pair_product_norm μ φ hφ hNorm (ψ p) (hψ p) (a p) (b p) (hpair p)
  have hF:∀p,MemLp (F p) 2 ν:=fun p=>(hX p).1.const_mul _
  have hΞ:MemLp Ξ 2 ν:=memLp_finset_sum _ (fun p _=>hF p)
  have hOrth:∀p q,p≠q→(∫x:S→E,F p x*F q x ∂ν)=0:=by
    intro p q hpq
    have heq:(fun x:S→E=>F p x*F q x)=fun x=> (c p*c q)*(X p x*X q x):=by funext x; unfold F; ring
    rw [heq,integral_const_mul]
    rw [actual_london_distinct_pair_overlap μ φ he (ψ p) (ψ q) (hL p) (hR p) (hL q) (hR q) _ _ _ _ (hpair p) (hpair q) (hDistinct p q hpq),mul_zero]
  have hΞnorm:(∫x:S→E,(Ξ x)^2 ∂ν)=B:=by
    have H:=actual_london_finite_orthogonal_square_norm μ F hF hOrth
    change (∫x:S→E,(∑p,F p x)^2 ∂ν)=_
    rw [H]
    unfold B londonGroupPairBudget
    apply Finset.sum_congr rfl
    intro p _
    have hEq:(fun x:S→E=>(F p x)^2)=fun x=>c p^2*(X p x)^2:=by funext x; unfold F; rw [mul_pow]
    rw [hEq,integral_const_mul,(hX p).2]
    have hC:(c p)^2=((r (a p) (b p))^6)⁻¹:=by unfold c; rw [inv_pow,←pow_mul]
    rw [hC]
  have hCross:(∫x:S→E,Φ x*Ξ x ∂ν)=0:=by
    have hEach:∀p,(∫x:S→E,Φ x*F p x ∂ν)=0:=by
      intro p
      have H: (fun x=>Φ x*F p x)=fun x=>c p*(Φ x*X p x):=by funext x; unfold F; ring
      rw [H,integral_const_mul]
      rw [(actual_london_ground_pair_interaction_selection μ φ he (ψ p) (hL p) (hR p) _ _ (hpair p)).1,mul_zero]
    have H:(fun x:S→E=>Φ x*Ξ x)=fun x=>∑p,Φ x*F p x:=by funext x; unfold Ξ londonPairExcitation F X c; rw [Finset.mul_sum]
    have hI:∀p,Integrable (fun x:S→E=>Φ x*F p x) ν:=fun p=>hΦ.1.integrable_mul (hF p)
    rw [H,integral_finset_sum _ (fun p _=>hI p)]
    simp [hEach]
  have hB:0≤B:=by
    unfold B londonGroupPairBudget
    exact Finset.sum_nonneg (fun p _=>mul_nonneg (by positivity) (integral_nonneg (fun z=>sq_nonneg _)))
  have hBp:0<1+B:=by linarith
  have hU:MemLp (fun x:S→E=>Φ x-Ξ x) 2 ν:=hΦ.1.sub hΞ
  have hUnorm:(∫x:S→E,(Φ x-Ξ x)^2 ∂ν)=1+B:=by
    have hEq:(fun x:S→E=>(Φ x-Ξ x)^2)=fun x=> (Φ x)^2+(Ξ x)^2-2*(Φ x*Ξ x):=by funext x; ring
    have hΦI:Integrable (fun x:S→E=>Φ x^2) ν:=hΦ.1.integrable_sq
    have hΞI:Integrable (fun x:S→E=>Ξ x^2) ν:=hΞ.integrable_sq
    have hSumI:Integrable (fun x:S→E=>Φ x^2+Ξ x^2) ν:=hΦI.add hΞI
    have hPrI:Integrable (fun x:S→E=>Φ x*Ξ x) ν:=hΦ.1.integrable_mul hΞ
    have h2I:Integrable (fun x:S→E=>2*(Φ x*Ξ x)) ν:=hPrI.const_mul 2
    rw [hEq,integral_sub hSumI h2I,integral_add hΦI hΞI,hΦ.2,hΞnorm,integral_const_mul,hCross]
    ring
  have hEq:londonCorrelatedGroupTrial μ φ ψ a b r=
      fun x:S→E=>(Φ x-Ξ x)*(Real.sqrt (1+B))⁻¹:=by funext x; rfl
  refine ⟨?_,hΞnorm,hCross,?_⟩
  · rw [hEq]; exact hU.mul_const _
  · rw [hEq]
    have H:(fun x:S→E=>((Φ x-Ξ x)*(Real.sqrt (1+B))⁻¹)^2)=fun x=>(Φ x-Ξ x)^2*(1+B)⁻¹:=by
      funext x; rw [mul_pow,inv_pow,Real.sq_sqrt hBp.le]
    rw [H,integral_mul_const,hUnorm,mul_inv_cancel₀ hBp.ne']

#print axioms actual_london_ground_pair_interaction_selection
#print axioms actual_london_distinct_pair_overlap
#print axioms actual_london_normalized_correlated_group_trial
end
end LondonLower
