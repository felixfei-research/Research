import ASEPFiniteRangeFiniteGradientComparison
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeFinitePathKernel {ι:Type*} [Fintype ι] (q:ι→ι→ℝ) (hq:∀i j,0≤q i j)
    (f:ι→ℝ) (h:asepFiniteRangeFiniteBalancedGradient q f=0) {i j:ι}
    (hp:Relation.ReflTransGen (fun i j=>q i j≠0) i j):f i=f j:=by
  induction hp with
  | refl=>rfl
  | @tail b c _ hq' ih=>
    have H:=asepFiniteRangeFiniteBalancedKernel q hq f h b c
    rw [ih]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hq')).symm

theorem asepFiniteRangeFiniteBalancedEnergyNormBound {ι:Type*} [Fintype ι] (q:ι→ι→ℝ)
    (hq:∀i j,0≤q i j) (f:ι→ℝ):
    asepFiniteRangeFiniteBalancedEnergy q f≤(Fintype.card ι:ℝ)^2*‖asepFiniteRangeFiniteBalancedGradient q f‖^2:=by
  let G:=asepFiniteRangeFiniteBalancedGradient q f
  have H(i j:ι):q i j*(f j-f i)^2≤‖G‖^2:=by
    have h:=norm_le_pi_norm G (i,j)
    have h2:=mul_self_le_mul_self (norm_nonneg _) h
    change |Real.sqrt (q i j)*(f j-f i)| * |Real.sqrt (q i j)*(f j-f i)|≤‖G‖*‖G‖ at h2
    rw [←pow_two,←pow_two,sq_abs,mul_pow,Real.sq_sqrt (hq i j)] at h2
    exact h2
  unfold asepFiniteRangeFiniteBalancedEnergy
  calc
    _≤∑i:ι,∑j:ι,‖G‖^2:=Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>H i j
    _=_:=by simp [G,Finset.sum_const,nsmul_eq_mul,pow_two,mul_assoc]

theorem asepFiniteRangeFinitePathEnergyComparison {ι:Type*} [Fintype ι]
    (p q:ι→ι→ℝ) (hp:∀i j,0≤p i j) (hq:∀i j,0≤q i j)
    (hpath:∀i j,p i j≠0→Relation.ReflTransGen (fun a b=>q a b≠0) i j):
    ∃C:ℝ,0≤C∧∀f,asepFiniteRangeFiniteBalancedEnergy p f≤C*asepFiniteRangeFiniteBalancedEnergy q f:=by
  have hk(f:ι→ℝ)(hf:asepFiniteRangeFiniteBalancedGradient q f=0):asepFiniteRangeFiniteBalancedGradient p f=0:=by
    funext e
    change Real.sqrt (p e.1 e.2)*(f e.2-f e.1)=0
    by_cases h0:p e.1 e.2=0
    · simp [h0]
    rw [←asepFiniteRangeFinitePathKernel q hq f hf (hpath e.1 e.2 h0),sub_self,mul_zero]
  obtain ⟨C,hC,hE⟩:=asepFiniteRangeFiniteGradientComparison (asepFiniteRangeFiniteBalancedGradient q)
    (asepFiniteRangeFiniteBalancedGradient p) hk
  refine ⟨(Fintype.card ι:ℝ)^2*C^2,by positivity,fun f=>?_⟩
  have h1:=asepFiniteRangeFiniteBalancedEnergyNormBound p hp f
  have h2:=hE f
  have h3:=asepFiniteRangeFiniteBalancedGradientEnergy q hq f
  have h4:‖asepFiniteRangeFiniteBalancedGradient p f‖^2≤C^2*asepFiniteRangeFiniteBalancedEnergy q f:=by
    have h5:=h2.trans (mul_le_mul_of_nonneg_left h3 hC)
    have hs:=mul_self_le_mul_self (norm_nonneg _) h5
    rw [←pow_two,←pow_two,mul_pow,Real.sq_sqrt (asepFiniteRangeFiniteBalancedEnergyNonneg q hq f)] at hs
    exact hs
  exact h1.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _))

#print axioms asepFiniteRangeFinitePathKernel
#print axioms asepFiniteRangeFinitePathEnergyComparison
end
end ASEPTwoPin
