import ASEPActualPalmCylinderLpFactorialNorm
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmHilbertAnalyticRangePair (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ)
    (V:Finset Site) (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hm:actualDegreeAtMost m g) (h:GlobalCloudL2) (P:ℝ→GlobalCloudL2→GlobalCloudL2)
    (lam:ℝ) (hlam:0<lam)
    (hP:∀t>0,∀u,‖P t u‖≤‖u‖)
    (hRec:∀n, inner ℂ h (actualPalmCylinderIterateLp ρ p V m g hG hm (n+1))=
      (lam:ℂ)*inner ℂ h (actualPalmCylinderIterateLp ρ p V m g hG hm n))
    (hDiff:∀x>0,ContDiffAt ℝ ⊤ (fun t=>(inner ℂ h (P t (actualPalmCylinderLp V g hG))).re) x)
    (hDer:∀n:ℕ,∀x>0,iteratedDeriv n (fun t=>(inner ℂ h (P t (actualPalmCylinderLp V g hG))).re) x=
       (inner ℂ h (P x (actualPalmCylinderIterateLp ρ p V m g hG hm n))).re)
    (hTaylor:∀t>0,∀k:ℕ,
      ‖P t (actualPalmCylinderLp V g hG)-
        ∑n∈Finset.range k,((t^n/(n.factorial:ℝ):ℝ):ℂ) • actualPalmCylinderIterateLp ρ p V m g hG hm n‖≤
      actualPalmTaylorEnvelope m ((26*(∑j:Fin 4,|p j|))*t) k * ‖actualPalmCylinderLp V g hG‖):
    (inner ℂ h (actualPalmCylinderLp V g hG)).re=0:=by
  let u:=actualPalmCylinderLp V g hG
  let U:=actualPalmCylinderIterateLp ρ p V m g hG hm
  let C:ℝ:=26*(∑j:Fin 4,|p j|)
  let K:ℝ:=‖h‖*‖u‖
  let F:ℝ→ℝ:=fun t=>(inner ℂ h (P t u)).re
  let a:ℕ→ℝ:=fun n=>(inner ℂ h (U n)).re
  have hC:0≤C:=by unfold C;positivity
  have hK:0≤K:=by unfold K;positivity
  have hnorm:∀n,∀w:GlobalCloudL2,‖w‖≤‖U n‖→|(inner ℂ h w).re|≤K*C^n*((m+n).factorial:ℝ)/(m.factorial:ℝ):=by
    intro n w hw
    calc
      _≤‖inner ℂ h w‖:=Complex.abs_re_le_norm _
      _≤‖h‖*‖w‖:=norm_inner_le_norm _ _
      _≤‖h‖*‖U n‖:=mul_le_mul_of_nonneg_left hw (norm_nonneg _)
      _≤‖h‖*((C^n*((m+n).factorial:ℝ)/(m.factorial:ℝ))*‖u‖):=
        mul_le_mul_of_nonneg_left (actualPalmCylinderIterateLpFactorialNorm ρ hρ hρ1 p V m g hG hm n) (norm_nonneg _)
      _=_:=by unfold K;ring
  have hzero:a 0=0:=by
    apply actualPalmScalarAnalyticRange F a lam hlam m C K hC hK
    · intro n
      unfold a U
      rw [hRec n]
      simp [Complex.mul_re, ←Complex.ofReal_pow, ←Complex.ofReal_natCast, ←Complex.ofReal_div]
    · intro n
      unfold a
      rw [abs_div,abs_of_nonneg (by positivity:0≤(n.factorial:ℝ))]
      apply (div_le_div_of_nonneg_right (hnorm n (U n) le_rfl) (by positivity)).trans_eq
      unfold actualPalmTaylorEnvelope;ring
    · intro t ht _ k
      let w:=P t u-∑n∈Finset.range k,((t^n/(n.factorial:ℝ):ℝ):ℂ) • U n
      have hpair:(inner ℂ h w).re=F t-∑n∈Finset.range k,(a n/(n.factorial:ℝ))*t^n:=by
        unfold w F a
        rw [inner_sub_right,Complex.sub_re,inner_sum]
        congr 1
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl;intro n _
        rw [inner_smul_right]
        simp [Complex.mul_re, ←Complex.ofReal_pow, ←Complex.ofReal_natCast, ←Complex.ofReal_div]
        ring
      rw [←hpair]
      calc
        _≤‖inner ℂ h w‖:=Complex.abs_re_le_norm _
        _≤‖h‖*‖w‖:=norm_inner_le_norm _ _
        _≤‖h‖*(actualPalmTaylorEnvelope m (C*t) k*‖u‖):=
          mul_le_mul_of_nonneg_left (hTaylor t ht k) (norm_nonneg _)
        _=_:=by unfold K;ring
    · exact hDiff
    · intro n x hx
      rw [hDer n x hx]
      exact hnorm n _ (hP x hx _)
    · intro t ht
      calc
        |F t|≤‖inner ℂ h (P t u)‖:=Complex.abs_re_le_norm _
        _≤‖h‖*‖P t u‖:=norm_inner_le_norm _ _
        _≤K:=mul_le_mul_of_nonneg_left (hP t ht u) (norm_nonneg _)
  exact hzero

#print axioms actualPalmHilbertAnalyticRangePair
end
end ASEPTwoPin
