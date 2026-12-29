import ASEPActualPalmHomogeneousBulkRaisePairing
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualBulkPureRaisingWeightedPair (ρ:ℝ) (S:Finset Site) (w:Site→ℂ) (f g:Finset Site→ℂ):ℂ:=
  ∑v∈S,w v*actualCylinderCoefficientInner g (fun B=>∑'a:Site,actualPureSkewConnector ρ a (a+v) f B)

theorem actualBulkPureRaisingWeightedPairExact (ρ:ℝ) (S:Finset Site) (w:Site→ℂ) (n:ℕ) (f g:Finset Site→ℂ)
    (hS:∀v∈S,v≠(0,0)∧neighbor (0,0) v)
    (hf:∀B,B.card≠n→f B=0) (hG:∀B,B.card≠n+1→g B=0)
    (hg:Summable fun X=>‖g X‖^2) (hE:complexExchangeEnergy n f≠⊤):
    actualBulkPureRaisingWeightedPair ρ S w f g=
      (2*(Real.sqrt (ρ*(1-ρ)):ℂ))*actualBulkWeightedPair S w n f g:=by
  unfold actualBulkPureRaisingWeightedPair actualBulkWeightedPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro v hv
  rw [actualHomogeneousBulkRaisePhysicalPair ρ v (hS v hv).1 (hS v hv).2 n f g hf hG hg hE]
  ring

theorem actualDegreeBoundedCutoffHomogeneous (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (f:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hF:∀B,B.card≠n→f B=0):
    ∀B,B.card≠n→actualDegreeBoundedCutoff n p hp hb f hf B=0:=by
  intro B hB
  unfold actualDegreeBoundedCutoff
  split_ifs with hn
  · exact actualPhysicalBoundedMultiplier_homogeneous n hn p hp hb f hf B hB
  · exact hF B hB

theorem actualBulkPureRaisingSquaredCutoffBound (ρ:ℝ) (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (M1 M2 γ c C R:ℝ) (hR:0<R) (hM1:0≤M1) (hM2:0≤M2) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (hχ1:∀x,0≤χ1 x∧χ1 x≤1) (hχ2:∀x,0≤χ2 x∧χ2 x≤1)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2) (hU:∀n B,B.card≠n→u n B=0)
    (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (S:Finset Site) (w:Site→ℂ) (hS:∀v∈S,v≠(0,0)∧neighbor (0,0) v):
    let p:=fun n=>actualCutoffTorusSymbol χ1 χ2 γ c C R n
    let hp:=fun n=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
    let hb:=fun n=>actualCutoffTorusSymbol_bound χ1 χ2 hχ1 hχ2 γ c C R n
    let Fu:=fun n=>actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (u n) (hu n)
    let F2u:=fun n=>actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (Fu n) (actualDegreeBoundedCutoffL2 n (p n) (hp n) (hb n) (u n) (hu n))
    (∑'k:ℕ,ENNReal.ofReal (‖actualBulkPureRaisingWeightedPair ρ S w (u (k+1)) (F2u (k+2))-
      actualBulkPureRaisingWeightedPair ρ S w (F2u (k+1)) (u (k+2))‖))≤
      ENNReal.ofReal ‖2*(Real.sqrt (ρ*(1-ρ)):ℂ)‖*
      ((∑v∈S,ENNReal.ofReal (‖w v‖)) *
        (ENNReal.ofReal (Real.sqrt (8800*(Real.log 3+1/γ+c+|Real.log C|+1))*((M1+2*M2)/R))*
        ∑'n,complexExchangeEnergy n (u n))):=by
  intro p hp hb Fu F2u
  have hFu:∀n,Summable fun B=>‖Fu n B‖^2:=fun n=>actualDegreeBoundedCutoffL2 n (p n) (hp n) (hb n) (u n) (hu n)
  have hF2:∀n,Summable fun B=>‖F2u n B‖^2:=fun n=>actualDegreeBoundedCutoffL2 n (p n) (hp n) (hb n) (Fu n) (hFu n)
  have hFh:∀n B,B.card≠n→Fu n B=0:=fun n=>actualDegreeBoundedCutoffHomogeneous n (p n) (hp n) (hb n) (u n) (hu n) (hU n)
  have hF2h:∀n B,B.card≠n→F2u n B=0:=fun n=>actualDegreeBoundedCutoffHomogeneous n (p n) (hp n) (hb n) (Fu n) (hFu n) (hFh n)
  have he:∀n,complexExchangeEnergy n (u n)≠⊤:=fun n=>ne_top_of_le_ne_top hE (ENNReal.le_tsum n)
  have hF2E:∀n,complexExchangeEnergy n (F2u n)≠⊤:=fun n=>ne_top_of_le_ne_top (he n)
    ((actualDegreeBoundedCutoffEnergy n (p n) (hp n) (hb n) (Fu n) (hFu n)).trans
      (actualDegreeBoundedCutoffEnergy n (p n) (hp n) (hb n) (u n) (hu n)))
  have H (k:ℕ):actualBulkPureRaisingWeightedPair ρ S w (u (k+1)) (F2u (k+2))-
      actualBulkPureRaisingWeightedPair ρ S w (F2u (k+1)) (u (k+2))=
      (2*(Real.sqrt (ρ*(1-ρ)):ℂ))*(actualBulkWeightedPair S w (k+1) (u (k+1)) (F2u (k+2))-
        actualBulkWeightedPair S w (k+1) (F2u (k+1)) (u (k+2))):=by
    rw [actualBulkPureRaisingWeightedPairExact ρ S w (k+1) _ _ hS (hU _) (hF2h _) (hF2 _) (he _),
      actualBulkPureRaisingWeightedPairExact ρ S w (k+1) _ _ hS (hF2h _) (hU _) (hu _) (hF2E _)]
    ring
  have hnorm (k:ℕ):ENNReal.ofReal (‖actualBulkPureRaisingWeightedPair ρ S w (u (k+1)) (F2u (k+2))-actualBulkPureRaisingWeightedPair ρ S w (F2u (k+1)) (u (k+2))‖)=
      ENNReal.ofReal ‖2*(Real.sqrt (ρ*(1-ρ)):ℂ)‖*ENNReal.ofReal ‖actualBulkWeightedPair S w (k+1) (u (k+1)) (F2u (k+2))-actualBulkWeightedPair S w (k+1) (F2u (k+1)) (u (k+2))‖:=by
    rw [H,norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
  simp_rw [hnorm]
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_left' (actualBulkWeightedSquaredCutoffBound χ1 χ2 hm1 hm2 M1 M2 γ c C R hR hM1 hM2 hγ hγ1 hc hC hχ1 hχ2 hLip1 hLip2 u hu hE S w hS) _

#print axioms actualBulkPureRaisingSquaredCutoffBound
end
end ASEPTwoPin
