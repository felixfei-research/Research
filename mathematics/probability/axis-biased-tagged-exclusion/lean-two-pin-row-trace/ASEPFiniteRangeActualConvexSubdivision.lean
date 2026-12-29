import ASEPFiniteRangeActualConvexUniformForms
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangePositiveRateExt {D:Finset Site} (p q:ASEPFiniteRangePositiveRate D) (h:p.rate=q.rate):p=q:=by
  cases p
  cases q
  simp_all

theorem asepFiniteRangeConvexRateZero (D:Finset Site) (p q:ASEPFiniteRangePositiveRate D):
    asepFiniteRangeConvexRate D p q 0 (by norm_num) (by norm_num)=p:=by
  apply asepFiniteRangePositiveRateExt
  funext z
  simp [asepFiniteRangeConvexRate]

theorem asepFiniteRangeConvexRateOne (D:Finset Site) (p q:ASEPFiniteRangePositiveRate D):
    asepFiniteRangeConvexRate D p q 1 (by norm_num) (by norm_num)=q:=by
  apply asepFiniteRangePositiveRateExt
  funext z
  simp [asepFiniteRangeConvexRate]

theorem asepFiniteRangeActualConvexSubdivision (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (p q r t:ASEPFiniteRangePositiveRate D)
    (K C:ℝ) (hK:1≤K) (hC:0≤C)
    (hRate:∀z,q.rate z-p.rate z=r.rate z-t.rate z)
    (hPQ:∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD q f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f)
    (hQP:∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD q f)
    (hsector:∀u v:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ ((asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD r-asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD t) u) v.1‖≤
        C*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD p u‖*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD p v‖)
    (lam:ℕ→ℝ) (hlam:∀n,0<lam n)
    (H:ASEPFiniteRangeActualKVSeqData ρ hρ hρ1 D hD hD' p lam hlam):
    ASEPFiniteRangeActualKVSeqData ρ hρ hρ1 D hD hD' q lam hlam:=by
  obtain ⟨N,hN⟩:=exists_nat_gt (2*C*K^2+1)
  have hN0:0<(N:ℝ):=by nlinarith [sq_nonneg K,mul_nonneg hC (sq_nonneg K)]
  let δ:ℝ:=1/(N:ℝ)
  have hδ:‖(δ:ℂ)‖*2*(C*K^2)<1:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤δ)]
    unfold δ
    have H':(N:ℝ)⁻¹*(2*(C*K^2))<1:=by
      rw [←div_eq_inv_mul]
      apply (div_lt_iff₀ hN0).mpr
      nlinarith only [hN]
    convert H' using 1 <;> ring
  let R(n:ℕ)(hn:n≤N):ASEPFiniteRangePositiveRate D:=
    asepFiniteRangeConvexRate D p q ((n:ℝ)/(N:ℝ)) (by positivity)
      ((div_le_iff₀ hN0).mpr (by rw [one_mul];exact_mod_cast hn))
  have hR:∀n(hn:n≤N),ASEPFiniteRangeActualKVSeqData ρ hρ hρ1 D hD hD' (R n hn) lam hlam:=by
    intro n
    induction n with
    | zero=>
      intro hn
      have he:R 0 hn=p:=by apply asepFiniteRangePositiveRateExt;funext z;simp [R,asepFiniteRangeConvexRate]
      rwa [he]
    | succ n ih=>
      intro hn
      have hn':n≤N:=Nat.le_of_succ_le hn
      have hStep:(R (n+1) hn).rate=fun z=>(R n hn').rate z+δ*(r.rate z-t.rate z):=by
        funext z
        change (1-((n+1:ℕ):ℝ)/(N:ℝ))*p.rate z+((n+1:ℕ):ℝ)/(N:ℝ)*q.rate z=
          (1-(n:ℝ)/(N:ℝ))*p.rate z+(n:ℝ)/(N:ℝ)*q.rate z+δ*(r.rate z-t.rate z)
        rw [←hRate]
        unfold δ
        push_cast
        ring
      have hs:0≤(n:ℝ)/(N:ℝ):=by positivity
      have hs1:(n:ℝ)/(N:ℝ)≤1:=(div_le_iff₀ hN0).mpr (by rw [one_mul];exact_mod_cast hn')
      have ht:0≤((n+1:ℕ):ℝ)/(N:ℝ):=by positivity
      have ht1:((n+1:ℕ):ℝ)/(N:ℝ)≤1:=(div_le_iff₀ hN0).mpr (by rw [one_mul];exact_mod_cast hn)
      exact asepFiniteRangeActualKVSeqStep ρ hρ hρ1 D hD hD' (R n hn') r t (R (n+1) hn) δ (K^2) (K^2) (C*K^2)
        (sq_nonneg K) (sq_nonneg K) (mul_nonneg hC (sq_nonneg K)) hδ hStep
        (asepFiniteRangeActualConvexPairComparison ρ hρ hρ1 D hD p q K hK hPQ hQP _ _ hs hs1 ht ht1)
        (asepFiniteRangeActualConvexPairComparison ρ hρ hρ1 D hD p q K hK hPQ hQP _ _ ht ht1 hs hs1)
        (asepFiniteRangeActualConvexUniformSector ρ hρ hρ1 D hD p q r t K C hK hC hPQ hQP hsector _ hs hs1)
        lam hlam (ih hn')
  have he:R N le_rfl=q:=by
    apply asepFiniteRangePositiveRateExt
    funext z
    simp [R,asepFiniteRangeConvexRate,ne_of_gt hN0]
  rw [←he]
  exact hR N le_rfl

#print axioms asepFiniteRangePositiveRateExt
#print axioms asepFiniteRangeConvexRateZero
#print axioms asepFiniteRangeConvexRateOne
#print axioms asepFiniteRangeActualConvexSubdivision
end
end ASEPTwoPin
