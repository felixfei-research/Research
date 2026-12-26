import LondonActualGroupInteractionSupport
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {P:Type*} [Fintype P] [DecidableEq P]

/-- Actual literal within-group neutral potential. -/
def londonGroupNeutralPotential (y:S→E)(a d:P→S)(x:S→E):ℝ:=
  ∑p:P,londonNeutralPairPotential (y (d p)-y (a p)) (x (a p)) (x (d p))

/-- Genuine total interaction energy of the actual normalized group
trial. Radial ground expectation is zero; the only linear terms are
the matching pair readouts; the residual quadratic term is bounded
by the physical max pair potential times the actual total excitation
norm. All interactions are integrable on the true separated support.
The normalized denominator is the literal group pair budget. -/
theorem actual_london_within_group_interaction_ledger (hDim:Module.finrank ℝ E=3)
    (χ χ':ℝ→ℝ)(hχ:Continuous χ)(hχ':Continuous χ')(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (hχ'out:∀t≥(1/10:ℝ),χ' t=0)
    (s:S→ℝ)(hs:∀i,0<s i)(y:S→E)
    (ψ:P→E→E→ℝ)(hψ:∀p,MemLp (fun z:E×E=>ψ p z.1 z.2) 2 (μ.prod μ))
    (hL:∀p x z,ψ p (-x) z= -ψ p x z)(hRt:∀p x z,ψ p x (-z)= -ψ p x z)
    (L:ℝ)(hLs:∀i,L≤s i/10)
    (hSuppL:∀p x z,L≤‖x‖→ψ p x z=0)(hSuppR:∀p x z,L≤‖z‖→ψ p x z=0)
    (a d:P→S)(hpair:∀p,a p≠d p)(hDistinct:∀p q,p≠q→({a p,d p}:Finset S)≠{a q,d q})
    {R:ℝ}(hR:0<R)(hSep:∀p,R≤‖y (d p)-y (a p)‖)
    (hsa:∀p,s (a p)≤‖y (d p)-y (a p)‖)(hsd:∀p,s (d p)≤‖y (d p)-y (a p)‖)
    (hMatchingI:∀p,Integrable (fun z:E×E=>
       londonGroundCutOrbital μ χ (s (a p)) z.1*londonGroundCutOrbital μ χ (s (d p)) z.2*
       ψ p z.1 z.2*londonNeutralPairPotential (y (d p)-y (a p)) z.1 z.2) (μ.prod μ)):
    let φ:=fun i:S=>londonGroundCutOrbital μ χ (s i)
    let r:=fun i j:S=>‖y j-y i‖
    let B:=londonGroupPairBudget μ ψ a d r
    let T:=fun p:P=>∫z:E×E,φ (a p) z.1*φ (d p) z.2*ψ p z.1 z.2*
      londonNeutralPairPotential (y (d p)-y (a p)) z.1 z.2 ∂μ.prod μ
    let W:=londonCorrelatedGroupTrial μ φ ψ a d r
    Integrable (fun x:S→E=>(W x)^2*londonGroupNeutralPotential y a d x) (Measure.pi (fun _:S=>μ)) ∧
    |(∫x:S→E,(W x)^2*londonGroupNeutralPotential y a d x ∂Measure.pi (fun _:S=>μ))+
      (2/(1+B))*(∑p,((r (a p) (d p))^3)⁻¹*T p)|≤8*(Fintype.card P:ℝ)*R⁻¹*B/(1+B):=by
  intro φ r B T W
  let ν:=Measure.pi (fun _:S=>μ)
  let Φ:=londonGroundProduct φ
  let X:=fun p:P=>londonPairOrbitalProduct φ (ψ p) (a p) (d p)
  let c:=fun p:P=>((r (a p) (d p))^3)⁻¹
  let Ξ:=londonPairExcitation φ ψ a d r
  let V:=fun p:P=>fun x:S→E=>londonNeutralPairPotential (y (d p)-y (a p)) (x (a p)) (x (d p))
  have hCut:=fun i:S=>actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout (hs i)
  have hφC:∀i,Continuous (φ i):=by intro i; unfold φ londonGroundCutOrbital londonGroundCutRaw londonHydrogenOrbital londonHydrogenRaw; fun_prop
  have hφ:∀i,MemLp (φ i) 2 μ:=fun i=>(memLp_two_iff_integrable_sq (hφC i).aestronglyMeasurable).2 (hCut i).2.1.1
  have hNorm:∀i,(∫x:E,(φ i x)^2 ∂μ)=1:=fun i=>(hCut i).2.1.2
  have he:∀i x,φ i (-x)=φ i x:=fun i x=>(hCut i).2.2.1 _ _ (norm_neg _)
  have hφS:∀i x,s i/10≤‖x‖→φ i x=0:=fun i=>(hCut i).2.2.2
  have hΦ:MemLp Φ 2 ν:=(actual_london_ground_product_norm μ φ hφ hNorm).1
  have hX:∀p,MemLp (X p) 2 ν:=fun p=>(actual_london_pair_product_norm μ φ hφ hNorm (ψ p) (hψ p) _ _ (hpair p)).1
  have hΞ:MemLp Ξ 2 ν:=memLp_finset_sum _ (fun p _=>(hX p).const_mul _)
  have hΞnorm:(∫x:S→E,(Ξ x)^2 ∂ν)=B:=(actual_london_normalized_correlated_group_trial μ φ hφ hNorm he ψ hψ hL hRt a d hpair hDistinct r).2.1
  have hB:0≤B:=by rw [←hΞnorm]; exact integral_nonneg (fun _=>sq_nonneg _)
  have hBp:0<1+B:=by linarith
  have hΦS:∀x k,s k/10≤‖x k‖→Φ x=0:=fun x k hk=>london_ground_product_outside_zero φ s hφS x k hk
  have hXS:∀p x k,s k/10≤‖x k‖→X p x=0:=fun p x k hk=>london_pair_product_outside_zero φ s hφS (ψ p) _ _ L hLs (hSuppL p) (hSuppR p) x k hk
  have hΞS:∀x k,s k/10≤‖x k‖→Ξ x=0:=by intro x k hk; unfold Ξ londonPairExcitation; change (∑p,c p*X p x)=0; simp [hXS _ x k hk]
  have hBound(F H:(S→E)→ℝ)(hf:MemLp F 2 ν)(hh:MemLp H 2 ν)
    (hfs:∀x k,s k/10≤‖x k‖→F x=0)(p:P):
      Integrable (fun x:S→E=>F x*H x*V p x) ν ∧
      |(∫x:S→E,F x*H x*V p x ∂ν)|≤8*‖y (d p)-y (a p)‖⁻¹*(∫x:S→E,|F x*H x| ∂ν):=
    london_supported_neutral_cross_integrable μ F H hf hh s hfs _ (hR.trans_le (hSep p)) _ _ (hsa p) (hsd p)
  have hGround:∀p,(∫x:S→E,Φ x*Φ x*V p x ∂ν)=0:=by
    intro p
    have hp:=(actual_london_hydrogen_neutral_pair_expectation_zero μ hDim χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out
      (hs (a p)) (y (d p)-y (a p)) (hsa p) (fun z:E=>φ (d p) z^2) (hφ (d p)).integrable_sq
      (by intro z hz; change (φ (d p) z)^2=0; rw [hφS (d p) z (by linarith [hsd p]),zero_pow (by decide:2≠0)]))
    let f:=fun k:S=>fun z:E=>(φ k z)^2
    let G:=fun x z:E=>φ (a p) x^2*φ (d p) z^2*londonNeutralPairPotential (y (d p)-y (a p)) x z
    have H:=actual_london_pair_integral_factor μ f (fun k=>(hφ k).integrable_sq) G hp.1 (a p) (d p) (hpair p)
    have hEq:(fun x:S→E=>Φ x*Φ x*V p x)=londonPairOrbitalProduct f G (a p) (d p):=by
      funext x
      unfold Φ londonGroundProduct V f G londonPairOrbitalProduct
      rw [←pow_two]
      -- actual factorization of square product
      rw [←Finset.prod_pow]
      rw [←Finset.mul_prod_erase Finset.univ (fun k=>φ k (x k)^2) (Finset.mem_univ (a p)),
          ←Finset.mul_prod_erase (Finset.univ.erase (a p)) (fun k=>φ k (x k)^2) (by simp [(hpair p).symm]:d p∈Finset.univ.erase (a p))]
      ring
    rw [hEq,H.2]
    have hp0:(∫p':E×E,G p'.1 p'.2 ∂μ.prod μ)=0:=hp.2
    rw [hp0,zero_mul]
  have hCross:∀q:P,(∫x:S→E,Φ x*Ξ x*V q x ∂ν)=c q*T q:=by
    intro q
    have hEq:(fun x:S→E=>Φ x*Ξ x*V q x)=fun x=>∑p,c p*(Φ x*X p x*V q x):=by
      funext x
      unfold Ξ londonPairExcitation; change Φ x*(∑p,c p*X p x)*V q x=_
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p _; ring
    rw [hEq,integral_finset_sum _ (fun p _=>(hBound Φ (X p) hΦ (hX p) hΦS q).1.const_mul _)]
    rw [Finset.sum_eq_single q]
    · rw [integral_const_mul]
      exact congrArg (fun v=>c q*v) ((actual_london_matching_pair_interaction_readout μ φ hφ hNorm (ψ q)
        (londonNeutralPairPotential (y (d q)-y (a q))) (a q) (d q) (hpair q) (hMatchingI q)).2)
    · intro p _ hpq
      have H:∃k:S,(a p=k∨d p=k)∧a q≠k∧d q≠k:=by
        by_contra HH
        push_neg at HH
        have Hsub:({a p,d p}:Finset S)⊆{a q,d q}:=by
          intro k hk
          simp only [Finset.mem_insert,Finset.mem_singleton] at hk ⊢
          have H:=HH k (hk.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm))
          by_cases Hq:k=a q
          · exact Or.inl Hq
          · exact Or.inr (H (Ne.symm Hq)).symm
        have Hcard:({a p,d p}:Finset S).card=({a q,d q}:Finset S).card:=by simp [hpair p,hpair q]
        exact hDistinct p q hpq (Finset.eq_of_subset_of_card_le Hsub Hcard.ge)
      rw [integral_const_mul]
      have Hzero:=(actual_london_ground_pair_interaction_selection μ φ he (ψ p) (hL p) (hRt p) (a p) (d p) (hpair p)).2
        (a q) (d q) (londonNeutralPairPotential (y (d q)-y (a q))) H
      change (∫x:S→E,Φ x*X p x*V q x ∂ν)=0 at Hzero
      rw [Hzero,mul_zero]
    · simp
  have hQuad:∀p,|(∫x:S→E,Ξ x*Ξ x*V p x ∂ν)|≤8*R⁻¹*B:=by
    intro p
    have H:=(hBound Ξ Ξ hΞ hΞ hΞS p).2
    have heq:(fun x:S→E=>|Ξ x*Ξ x|)=(fun x:S→E=>(Ξ x)^2):=by funext x; rw [←pow_two,abs_of_nonneg (sq_nonneg _)]
    rw [heq,hΞnorm] at H
    have H2:‖y (d p)-y (a p)‖⁻¹≤R⁻¹:=(inv_le_inv₀ (hR.trans_le (hSep p)) hR).2 (hSep p)
    exact H.trans (by gcongr)
  have hN:W=(fun x:S→E=>(Real.sqrt (1+B))⁻¹*(Φ x-Ξ x)):=by funext x; unfold W londonCorrelatedGroupTrial; rw [div_eq_inv_mul]
  have hEq:(fun x:S→E=>W x^2*londonGroupNeutralPotential y a d x)=fun x=>
    (1+B)⁻¹*(∑p,(Φ x*Φ x*V p x-2*(Φ x*Ξ x*V p x)+Ξ x*Ξ x*V p x)):=by
    funext x
    rw [hN,mul_pow,inv_pow,Real.sq_sqrt hBp.le]
    unfold londonGroupNeutralPotential
    change _*(∑p,V p x)=_
    rw [mul_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro p _; ring
  have hi:∀p,Integrable (fun x:S→E=>Φ x*Φ x*V p x-2*(Φ x*Ξ x*V p x)+Ξ x*Ξ x*V p x) ν:=
    fun p=>(((hBound Φ Φ hΦ hΦ hΦS p).1.sub ((hBound Φ Ξ hΦ hΞ hΦS p).1.const_mul 2)).add (hBound Ξ Ξ hΞ hΞ hΞS p).1)
  rw [hEq]
  refine ⟨(integrable_finset_sum _ (fun p _=>hi p)).const_mul _,?_⟩
  rw [integral_const_mul,integral_finset_sum _ (fun p _=>hi p)]
  have H:∀p:P,(∫x:S→E,Φ x*Φ x*V p x-2*(Φ x*Ξ x*V p x)+Ξ x*Ξ x*V p x ∂ν)=
       -2*c p*T p+(∫x:S→E,Ξ x*Ξ x*V p x ∂ν):=by
    intro p
    have H1:=integral_add ((hBound Φ Φ hΦ hΦ hΦS p).1.sub ((hBound Φ Ξ hΦ hΞ hΦS p).1.const_mul 2)) (hBound Ξ Ξ hΞ hΞ hΞS p).1
    have H2:=integral_sub (hBound Φ Φ hΦ hΦ hΦS p).1 ((hBound Φ Ξ hΦ hΞ hΦS p).1.const_mul 2)
    simp only [Pi.add_apply,Pi.sub_apply] at H1 H2
    rw [H1,H2,integral_const_mul,hGround,hCross]
    ring
  simp_rw [H,Finset.sum_add_distrib]
  have hCancel: (1+B)⁻¹*((∑p:P,-2*c p*T p)+(∑p:P,∫x:S→E,Ξ x*Ξ x*V p x ∂ν))+
      (2/(1+B))*(∑p:P,c p*T p)=(1+B)⁻¹*(∑p:P,∫x:S→E,Ξ x*Ξ x*V p x ∂ν):=by
    have heq:(∑p:P,-2*c p*T p)= -2*(∑p:P,c p*T p):=by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
    rw [heq]; ring
  rw [hCancel,abs_mul,abs_of_nonneg (inv_nonneg.mpr hBp.le)]
  have hQsum:|(∑p:P,∫x:S→E,Ξ x*Ξ x*V p x ∂ν)|≤8*(Fintype.card P:ℝ)*R⁻¹*B:=by
    calc
      _≤∑p:P,|(∫x:S→E,Ξ x*Ξ x*V p x ∂ν)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑p:P,8*R⁻¹*B:=Finset.sum_le_sum (fun p _=>hQuad p)
      _=_:=by simp; ring
  exact (mul_le_mul_of_nonneg_left hQsum (inv_nonneg.mpr hBp.le)).trans_eq (by ring)

#print axioms actual_london_within_group_interaction_ledger
end
end LondonLower
