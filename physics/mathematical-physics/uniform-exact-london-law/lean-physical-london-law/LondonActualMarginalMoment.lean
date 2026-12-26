import LondonActualHydrogenSecondMoment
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
/-- Actual pair marginal's second moment under a true compact support
condition on the two-site wave. -/
theorem actual_london_pair_marginal_second_moment
    (ψ:E→E→ℝ)(hψ:MemLp (fun z:E×E=>ψ z.1 z.2) 2 (μ.prod μ))
    (hL:∀x z,ψ (-x) z= -ψ x z)(hR:∀x z,ψ x (-z)= -ψ x z)
    {L:ℝ}(hLp:0≤L)(hSuppL:∀x z,L≤‖x‖→ψ x z=0)(hSuppR:∀x z,L≤‖z‖→ψ x z=0)
    (i j k:S)(hk:k=i∨k=j):
    Integrable (fun x:E=>‖x‖^2*londonPairRealMarginal μ ψ i j k x) μ ∧
    (∫x:E,‖x‖^2*londonPairRealMarginal μ ψ i j k x ∂μ)≤
      L^2*(∫z:E×E,(ψ z.1 z.2)^2 ∂μ.prod μ):=by
  let M:=londonPairRealMarginal μ ψ i j k
  have hM:=actual_london_pair_real_marginal μ ψ hψ hL hR i j k hk
  have hZero:∀x:E,L≤‖x‖→M x=0:=by
    intro x hx
    unfold M londonPairRealMarginal
    by_cases hki:k=i
    · simp [hki,hSuppL x _ hx]
    · have hkj:=hk.resolve_left hki
      rw [if_neg hki,if_pos hkj]
      simp [hSuppR _ x hx]
  have hPoint:∀x:E,‖x‖^2*M x≤L^2*M x:=by
    intro x
    by_cases h:L≤‖x‖
    · rw [hZero x h,mul_zero,mul_zero]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge h) 2) (hM.2.2.1 x)
  have hI:Integrable (fun x:E=>‖x‖^2*M x) μ:=by
    apply (hM.1.const_mul (L^2)).mono' ((continuous_norm.pow 2).aestronglyMeasurable.mul hM.1.1)
    apply Eventually.of_forall
    intro x
    change ‖‖x‖^2*M x‖≤L^2*M x
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hM.2.2.1 x))]
    exact hPoint x
  refine ⟨hI,?_⟩
  have H:=integral_mono hI (hM.1.const_mul (L^2)) hPoint
  rw [integral_const_mul,hM.2.1] at H
  exact H

def londonIncidentPairWeight (a b:P→S)(r:S→S→ℝ)(k:S):ℝ:=
  ∑p∈Finset.univ.filter (fun p=>k=a p∨k=b p),((r (a p) (b p))^6)⁻¹

include μ in
/-- The actual correlated wave's real signed marginal has the literal
second absolute moment bound used in the cross-group London estimates.
Evenness and mass cancellation come from the actual wave marginal
theorem, rather than separate assumptions. -/
theorem actual_london_correlated_marginal_second_moment
    (φ:S→E→ℝ)(hφ:∀i,MemLp (φ i) 2 μ)(hNorm:∀i,(∫x:E,(φ i x)^2 ∂μ)=1)
    (he:∀i x,φ i (-x)=φ i x)
    {G:ℝ}(hG:0≤G)(hφMom:∀i,Integrable (fun x:E=>‖x‖^2*(φ i x)^2) μ ∧
      (∫x:E,‖x‖^2*(φ i x)^2 ∂μ)≤G)
    (ψ:P→E→E→ℝ)(hψ:∀p,MemLp (fun z:E×E=>ψ p z.1 z.2) 2 (μ.prod μ))
    (hL:∀p x z,ψ p (-x) z= -ψ p x z)(hR:∀p x z,ψ p x (-z)= -ψ p x z)
    {L K:ℝ}(hLp:0≤L)(hK:0≤K)
    (hSuppL:∀p x z,L≤‖x‖→ψ p x z=0)(hSuppR:∀p x z,L≤‖z‖→ψ p x z=0)
    (hψMom:∀p,(∫z:E×E,(ψ p z.1 z.2)^2 ∂μ.prod μ)≤K)
    (a b:P→S)(hpair:∀p,a p≠b p)(hDistinct:∀p q,p≠q→({a p,b p}:Finset S)≠{a q,b q})
    (r:S→S→ℝ)(k:S):
    Integrable (fun x:E=>‖x‖^2*|londonCorrelatedSignedMarginal μ φ ψ a b r k x|) μ ∧
    (∫x:E,‖x‖^2*|londonCorrelatedSignedMarginal μ φ ψ a b r k x| ∂μ)≤
      K*(L^2+G)*londonIncidentPairWeight a b r k:=by
  classical
  let τ:=londonCorrelatedSignedMarginal μ φ ψ a b r k
  let B:=londonGroupPairBudget μ ψ a b r
  let M:=fun p=>londonPairRealMarginal μ (ψ p) (a p) (b p) k
  let N:=fun p=>∫z:E×E,(ψ p z.1 z.2)^2 ∂μ.prod μ
  let d:=fun p=>((r (a p) (b p))^6)⁻¹
  let I:=Finset.univ.filter (fun p=>k=a p∨k=b p)
  let J:=fun p x=>d p*(M p x-N p*(φ k x)^2)
  let F:=fun p x=>d p*(‖x‖^2*M p x+N p*(‖x‖^2*(φ k x)^2))
  have hM:=fun p hp=>actual_london_pair_real_marginal μ (ψ p) (hψ p) (hL p) (hR p) (a p) (b p) k hp
  have hMom:=fun p hp=>actual_london_pair_marginal_second_moment μ (ψ p) (hψ p) (hL p) (hR p) hLp (hSuppL p) (hSuppR p) (a p) (b p) k hp
  have hN:∀p,0≤N p:=fun p=>integral_nonneg (fun _=>sq_nonneg _)
  have hd:∀p,0≤d p:=by intro p; unfold d; positivity
  have hB:0≤B:=Finset.sum_nonneg (fun p _=>mul_nonneg (hd p) (hN p))
  have hτ:=actual_london_correlated_signed_marginal μ φ hφ hNorm he ψ hψ hL hR a b hpair hDistinct r k
  have hτEq:τ=fun x:E=>(∑p∈I,J p x)/(1+B):=by
    funext x; unfold τ londonCorrelatedSignedMarginal; change (∑p,if k=a p∨k=b p then J p x else 0)/(1+B)=_; rw [←Finset.sum_filter]
  have hPoint:∀x:E,‖x‖^2*|τ x|≤∑p∈I,F p x:=by
    intro x
    rw [hτEq]
    change ‖x‖^2*|(∑p∈I,J p x)/(1+B)|≤_
    rw [abs_div,abs_of_nonneg (by linarith:0≤1+B)]
    have H:|(∑p∈I,J p x)|/(1+B)≤|(∑p∈I,J p x)|:=div_le_self (abs_nonneg _) (by linarith)
    have hJJ:∀p∈I,‖x‖^2*|J p x|≤F p x:=by
      intro p hp
      have hPos:(0:ℝ)≤M p x:=(hM p (Finset.mem_filter.mp hp).2).2.2.1 x
      unfold J F
      rw [abs_mul,abs_of_nonneg (hd p)]
      have H:=abs_sub (M p x) (N p*(φ k x)^2)
      rw [abs_of_nonneg hPos,abs_of_nonneg (mul_nonneg (hN p) (sq_nonneg _))] at H
      calc
        _≤‖x‖^2*(d p*(M p x+N p*(φ k x)^2)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (hd p)) (sq_nonneg _)
        _=_:=by ring
    calc
      _≤‖x‖^2*|(∑p∈I,J p x)|:=mul_le_mul_of_nonneg_left H (sq_nonneg _)
      _≤‖x‖^2*(∑p∈I,|J p x|):=mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)
      _≤_:=by rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun p hp=>hJJ p hp)
  have hF:∀p∈I,Integrable (F p) μ:=by
    intro p hp
    exact ((hMom p (Finset.mem_filter.mp hp).2).1.add ((hφMom k).1.const_mul (N p))).const_mul (d p)
  have hI:Integrable (fun x:E=>‖x‖^2*|τ x|) μ:=by
    apply (integrable_finset_sum I hF).mono' ((continuous_norm.pow 2).aestronglyMeasurable.mul hτ.1.abs.1)
    apply Eventually.of_forall
    intro x
    change ‖‖x‖^2*|τ x|‖≤_
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
    exact hPoint x
  refine ⟨hI,?_⟩
  change (∫x:E,‖x‖^2*|τ x| ∂μ)≤K*(L^2+G)*(∑p∈I,d p)
  have H:=integral_mono hI (integrable_finset_sum I hF) hPoint
  rw [integral_finset_sum I hF] at H
  apply H.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have HM:=hMom p (Finset.mem_filter.mp hp).2
  have HI2:Integrable (fun x:E=>N p*(‖x‖^2*(φ k x)^2)) μ:=(hφMom k).1.const_mul _
  have H1:=mul_le_mul_of_nonneg_left (hφMom k).2 (hN p)
  unfold F
  rw [integral_const_mul,integral_add HM.1 HI2,integral_const_mul]
  have hNbound:N p≤K:=hψMom p
  have H2:=mul_le_mul_of_nonneg_right hNbound (sq_nonneg L)
  have H3:=mul_le_mul_of_nonneg_right hNbound hG
  have H4:=HM.2
  apply (mul_le_mul_of_nonneg_left (show (∫x:E,‖x‖^2*M p x ∂μ)+N p*(∫x:E,‖x‖^2*(φ k x)^2 ∂μ)≤K*(L^2+G) by nlinarith only [H1,H2,H3,H4]) (hd p)).trans_eq
  ring

include μ in
/-- Actual integrable even signed charge with finite second absolute
moment has integrable vector dipole and it vanishes exactly by
Haar reflection. -/
theorem actual_london_even_signed_density_zero_dipole (τ:E→ℝ)
    (hτ:Integrable τ μ)(hEven:∀x,τ (-x)=τ x)
    (hMom:Integrable (fun x:E=>‖x‖^2*|τ x|) μ):
    Integrable (fun x:E=>τ x • x) μ ∧
      (∫x:E,τ x • x ∂μ)=0:=by
  have hDom:Integrable (fun x:E=>|τ x|+‖x‖^2*|τ x|) μ:=hτ.abs.add hMom
  have hI:Integrable (fun x:E=>τ x • x) μ:=by
    apply hDom.mono' (hτ.1.smul continuous_id.aestronglyMeasurable)
    apply Eventually.of_forall
    intro x
    change ‖τ x • x‖≤_
    rw [norm_smul,Real.norm_eq_abs]
    have h:‖x‖≤1+‖x‖^2:=by nlinarith only [sq_nonneg (‖x‖-(1/2:ℝ))]
    have H:=mul_le_mul_of_nonneg_left h (abs_nonneg (τ x))
    linarith only [H]
  refine ⟨hI,?_⟩
  have hP:MeasurePreserving (MeasurableEquiv.neg E) μ μ:=Measure.measurePreserving_neg μ
  have H:=hP.integral_comp' (fun x:E=>τ x • x)
  have hEq:∀x:E,τ (MeasurableEquiv.neg E x) • (MeasurableEquiv.neg E x)=-(τ x • x):=by
    intro x; change τ (-x) • (-x)=_; rw [hEven,smul_neg]
  simp_rw [hEq] at H
  rw [integral_neg] at H
  let v:=∫x:E,τ x • x ∂μ
  have H2:-v=v:=H
  have h2:(2:ℝ) • v=0:=by
    calc
      _=v+v:=two_smul _ _
      _=(-v)+v:=congrArg (fun w:E=>w+v) H2.symm
      _=0:=neg_add_cancel v
  have hV:v=0:=by
    have h:=congrArg (fun x:E=>(1/2:ℝ) • x) h2
    simpa [smul_smul] using h
  exact hV

#print axioms actual_london_pair_marginal_second_moment
#print axioms actual_london_correlated_marginal_second_moment
#print axioms actual_london_even_signed_density_zero_dipole
end
end LondonLower
