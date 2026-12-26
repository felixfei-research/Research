import LondonActualSylvester

namespace LondonLower
noncomputable section
open Set MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {ι:Type*} [Fintype ι]

/-- Integrated two-sided half-energy estimate: the actual time
integrals give a uniform constant without an entrywise row sum. -/
theorem actual_sylvester_pair_energy_bound (a:ι→ℝ) (K:ι→ι→ℝ)
    {g κ:ℝ} (hg:0<g) (hκ:0≤κ) (ha:∀i,g≤a i)
    (hK:∀p q,|tensorPair K p q|≤κ*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q))
    (p q:ι→ℝ):
    |tensorPair (sylvesterWeighted a K) p q| ≤ κ/(4*g)*(euclidSq p+euclidSq q) := by
  have hap:∀i,0<a i:=fun i=>hg.trans_le (ha i)
  let F:=fun t:ℝ=>tensorPair K (sylvLeft a p t) (sylvRight a q t)
  let U:=fun t:ℝ=>euclidSq (sylvLeft a p t)
  let V:=fun t:ℝ=>euclidSq (sylvRight a q t)
  have ⟨hF,hEqF⟩:=actual_sylvester_pair_integral a K p q hap
  have ⟨hU,hEqU⟩:=actual_sylvester_left_sq_integral a p hap
  have ⟨hV,hEqV⟩:=actual_sylvester_right_sq_integral a q hap
  have hUB:∀ t,0≤U t:=fun t=>actual_euclidSq_nonneg _
  have hVB:∀ t,0≤V t:=fun t=>actual_euclidSq_nonneg _
  let W:=fun t:ℝ=>κ/(2*g)*(U t+g^2*V t)
  have hWI:Integrable W (volume.restrict (Ioi 0)):=(hU.add (hV.const_mul _)).const_mul _
  have hPoint:∀ t,|F t|≤W t:=by
    intro t
    have H:=sq_nonneg (Real.sqrt (U t)-g*Real.sqrt (V t))
    have H1:=Real.sq_sqrt (hUB t)
    have H2:=Real.sq_sqrt (hVB t)
    have H0:2*g*(Real.sqrt (U t)*Real.sqrt (V t))≤U t+g^2*V t:=by
      have H2':g^2*(Real.sqrt (V t))^2=g^2*V t:=congrArg (fun r:ℝ=>g^2*r) H2
      nlinarith only [H,H1,H2']
    have H3:Real.sqrt (U t)*Real.sqrt (V t)≤(U t+g^2*V t)/(2*g):=
      (le_div_iff₀ (mul_pos (by norm_num) hg)).2 (by linarith only [H0])
    have H4:=mul_le_mul_of_nonneg_left H3 hκ
    have HK:=hK (sylvLeft a p t) (sylvRight a q t)
    change |F t|≤κ/(2*g)*(U t+g^2*V t)
    unfold U V at H4
    change |F t|≤κ*Real.sqrt (euclidSq (sylvLeft a p t))*Real.sqrt (euclidSq (sylvRight a q t)) at HK
    have hE:κ*((euclidSq (sylvLeft a p t)+g^2*euclidSq (sylvRight a q t))/(2*g))=
        κ/(2*g)*(U t+g^2*V t):=by unfold U V;ring
    rw [hE] at H4
    exact HK.trans (by linarith only [H4])
  have hR: (∫ t:ℝ in Ioi 0,V t)≤euclidSq q/(2*g^2):=by
    change (∫ t:ℝ in Ioi 0,euclidSq (sylvRight a q t))≤_
    rw [hEqV]
    unfold euclidSq
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [←div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    have H:=pow_le_pow_left₀ hg.le (ha i) 2
    linarith only [H]
  have hInt:(∫ t:ℝ in Ioi 0,|F t|)≤∫ t:ℝ in Ioi 0,W t:=
    integral_mono (by simpa only [Real.norm_eq_abs] using hF.norm) hWI hPoint
  have hBound:(∫ t:ℝ in Ioi 0,W t)≤κ/(4*g)*(euclidSq p+euclidSq q):=by
    unfold W
    rw [integral_const_mul,integral_add hU (hV.const_mul _),integral_const_mul]
    change κ/(2*g)*((∫ t:ℝ in Ioi 0,euclidSq (sylvLeft a p t))+
      g^2*(∫ t:ℝ in Ioi 0,V t))≤_
    rw [hEqU]
    have H:=mul_le_mul_of_nonneg_left hR (sq_nonneg g)
    have E:g^2*(euclidSq q/(2*g^2))=euclidSq q/2:=by field_simp [hg.ne']
    rw [E] at H
    have H':euclidSq p/2+g^2*(∫ t:ℝ in Ioi 0,V t)≤euclidSq p/2+euclidSq q/2:=
      add_le_add_left H _
    have H'' := mul_le_mul_of_nonneg_left H' (show 0≤κ/(2*g) by positivity)
    convert H'' using 1 <;> ring
  have hAbs:=abs_integral_le_integral_abs (f:=F) (μ:=volume.restrict (Ioi 0))
  change |∫ t:ℝ in Ioi 0,F t|≤_ at hAbs
  have HF:(∫ t:ℝ in Ioi 0,F t)=tensorPair (sylvesterWeighted a K) p q:=hEqF
  rw [HF] at hAbs
  exact hAbs.trans (hInt.trans hBound)

lemma actual_euclidSq_zero (p:ι→ℝ) (h:euclidSq p=0):p=0:=by
  have E:weightedSq (fun _=>1) p=euclidSq p:=by simp [weightedSq,euclidSq]
  exact actual_weighted_sq_zero _ p (fun _=>by norm_num) (E.trans h)

lemma actual_euclidSq_scale (p:ι→ℝ) (c:ℝ):euclidSq (fun i=>c*p i)=c^2*euclidSq p:=by
  unfold euclidSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Uniform actual operator pairing estimate with sharp enough
constant κ/(2g) by independent normalization, no site-count loss. -/
theorem actual_sylvester_pair_norm (a:ι→ℝ) (K:ι→ι→ℝ)
    {g κ:ℝ} (hg:0<g) (hκ:0≤κ) (ha:∀i,g≤a i)
    (hK:∀p q,|tensorPair K p q|≤κ*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q))
    (p q:ι→ℝ):
    |tensorPair (sylvesterWeighted a K) p q|≤κ/(2*g)*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q):=by
  by_cases hp:euclidSq p=0
  · have E:=actual_euclidSq_zero p hp
    subst p
    simp [tensorPair,euclidSq]
  by_cases hq:euclidSq q=0
  · have E:=actual_euclidSq_zero q hq
    subst q
    simp [tensorPair,euclidSq]
  let x:=Real.sqrt (euclidSq p)
  let y:=Real.sqrt (euclidSq q)
  have hx:0<x:=Real.sqrt_pos.2 (lt_of_le_of_ne (actual_euclidSq_nonneg p) (Ne.symm hp))
  have hy:0<y:=Real.sqrt_pos.2 (lt_of_le_of_ne (actual_euclidSq_nonneg q) (Ne.symm hq))
  let P:=fun i=>x⁻¹*p i
  let Q:=fun i=>y⁻¹*q i
  have hP:euclidSq P=1:=by
    rw [actual_euclidSq_scale]
    have H:x^2=euclidSq p:=Real.sq_sqrt (actual_euclidSq_nonneg p)
    rw [←H]
    field_simp
  have hQ:euclidSq Q=1:=by
    rw [actual_euclidSq_scale]
    have H:y^2=euclidSq q:=Real.sq_sqrt (actual_euclidSq_nonneg q)
    rw [←H]
    field_simp
  have H:=actual_sylvester_pair_energy_bound a K hg hκ ha hK P Q
  rw [hP,hQ] at H
  have H':|tensorPair (sylvesterWeighted a K) P Q|≤κ/(2*g):=by
    convert H using 1 <;> ring
  have Ep:p=(fun i=>x*P i):=by funext i;unfold P;field_simp
  have Eq:q=(fun i=>y*Q i):=by funext i;unfold Q;field_simp
  have E:tensorPair (sylvesterWeighted a K) p q=x*y*tensorPair (sylvesterWeighted a K) P Q:=by
    conv_lhs => rw [Ep,Eq]
    exact actual_tensor_pair_scale _ P Q x y
  rw [E,abs_mul,abs_of_pos (mul_pos hx hy)]
  have hmul:=mul_le_mul_of_nonneg_left H' (mul_nonneg hx.le hy.le)
  change _≤κ/(2*g)*x*y
  nlinarith only [hmul]

#print axioms actual_sylvester_pair_energy_bound
#print axioms actual_sylvester_pair_norm
end
end LondonLower
