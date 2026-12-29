import ASEPActualPalmCommonPinWeightedContinuity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 2400000

theorem actualCommonPinDifferenceFullWeightedBound (n:ℕ) (hn:0<n) (ρ:ℝ) (v:Fin 2→ℝ) (z:Site)
    (p q:UnitTorus2→ℝ) (hp:Measurable p) (hq:Measurable q) (hb:∀w,0≤p w∧p w≤1) (hc:∀w,0≤q w∧q w≤1)
    (u g:GlobalCloudL2) (hU:∀B,B.card≠n→u B=0) (hG:∀B,B.card≠n+1→g B=0) (hE:complexExchangeEnergy (n+1) g≠⊤):
    ENNReal.ofReal (‖actualPalmMergedPinPair ρ v z u (actualFixedCutoffLp (n+1) (by omega) q hq hc g)-
      actualPalmMergedPinPair ρ v z (actualFixedCutoffLp n hn p hp hb u) g‖^2)≤
      4*actualCommonLowParentWeight n*actualDegreeDriftLogMass n ρ v u*complexExchangeEnergy (n+1) g:=by
  let U:=actualFixedCutoffLp n hn p hp hb u
  let G:=actualFixedCutoffLp (n+1) (by omega) q hq hc g
  let P:=actualPalmMergedPinPair ρ v z
  have hE':complexExchangeEnergy (n+1) G≤complexExchangeEnergy (n+1) g:=actualFixedCutoffLpEnergy _ _ _ _ _ _
  have hD:actualDegreeDriftLogMass n ρ v U≤actualDegreeDriftLogMass n ρ v u:=actualDegreeDriftLogMassCutoffContraction n hn ρ v p hp hb u
  have h1:ENNReal.ofReal (‖P u G‖^2)≤actualCommonLowParentWeight n*actualDegreeDriftLogMass n ρ v u*complexExchangeEnergy (n+1) g:=
    (actualPalmMergedPinFullWeightedBound n ρ v z u G hU (actualFixedCutoffLpHomogeneous _ _ _ _ _ _) (ne_top_of_le_ne_top hE hE')).trans
      (mul_le_mul_left' hE' _)
  have h2:ENNReal.ofReal (‖P U g‖^2)≤actualCommonLowParentWeight n*actualDegreeDriftLogMass n ρ v u*complexExchangeEnergy (n+1) g:=
    (actualPalmMergedPinFullWeightedBound n ρ v z U g (actualFixedCutoffLpHomogeneous _ _ _ _ _ _) hG hE).trans
      (mul_le_mul_right' (mul_le_mul_left' hD _) _)
  have h:ENNReal.ofReal (‖P u G-P U g‖^2)≤2*(ENNReal.ofReal (‖P u G‖^2)+ENNReal.ofReal (‖P U g‖^2)):=by
    rw [←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg (‖P u G‖-‖P U g‖),norm_sub_le (P u G) (P U g),sq_nonneg (‖P u G-P U g‖),mul_nonneg (norm_nonneg (P u G-P U g)) (sub_nonneg.mpr (norm_sub_le (P u G) (P U g)))]
  exact h.trans ((mul_le_mul_left' (add_le_add h1 h2) 2).trans_eq (by ring))

theorem actualPalmCommonPinGlobalMixedBound (ρ:ℝ) (v:Fin 2→ℝ) (z:Site)
    (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (M1 M2 γ c C:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C):
    let r:=fun n=>√(C*actualVacancyCutoffDelta γ c (n+1))
    ∃ N:ℕ,∃K:ℝ≥0∞,K≠⊤∧∀ (u g:ℕ→GlobalCloudL2)
      (hU:∀n B,B.card≠n→u n B=0) (hG:∀n B,B.card≠n→g n B=0)
      (hEu:(∑'n,complexExchangeEnergy n (u n))≠⊤) (hEg:(∑'n,complexExchangeEnergy n (g n))≠⊤)
      (hM:(∑'k:ℕ,actualCommonLowParentWeight (k+1)*actualCommonLowRadiusMass (k+1) (by omega) (r (k+1)) ρ v (u (k+1)) (actualReferenceVecL2 (u (k+1))))≠⊤)
      (hD:∀k,actualDegreeDriftLogMass (k+1) ρ v (u (k+1))≠⊤)
      (i:ℕ) (I:Finset ℕ),
      let p:=fun n=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
      let hp:=fun n=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n
      let hb:=fun n=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n
      let F:=fun n=>actualDegreeCutoffPack n (p n) (hp n) (hb n)
      let B:=fun k:ℕ=>actualCommonLowParentWeight (k+1)*actualCommonLowRadiusMass (k+1) (by omega) (r (k+1)) ρ v (u (k+1)) (actualReferenceVecL2 (u (k+1)))
      ENNReal.ofReal ((∑k∈I,‖actualPalmMergedPinPair ρ v z (u (k+1)) (F (k+2) (g (k+2)))-
        actualPalmMergedPinPair ρ v z (F (k+1) (u (k+1))) (g (k+2))‖)^2)≤
      K*((∑'n,complexExchangeEnergy n (u n))+(∑'k:ℕ,B k)+∑k∈Finset.range N,actualDegreeDriftLogMass (k+1) ρ v (u (k+1)))*
        (∑'n,complexExchangeEnergy n (g n)):=by
  intro r
  obtain ⟨K,hK,hKb⟩:=actualCommonPinTailWeights (M1+M2) γ c C ρ (by positivity) hγ hγ1 hc hC v
  obtain ⟨N,hN⟩:=actualCommonPinRadiusTail γ c C hγ hγ1 hc hC
  let K0:=8+18*K+4*actualCommonLowParentWeight (N+1)
  have hK0:K0≠⊤:=by unfold K0 actualCommonLowParentWeight;finiteness
  refine ⟨N,K0,hK0,?_⟩
  intro u g hU hG hEu hEg hM hD i I p hp hb F B
  let Eu:=fun k:ℕ=>complexExchangeEnergy (k+1) (u (k+1))
  let Eg:=fun k:ℕ=>complexExchangeEnergy (k+2) (g (k+2))
  let M:=fun k=>Eu k+B k+(if k<N then actualDegreeDriftLogMass (k+1) ρ v (u (k+1)) else 0)
  let P:=fun k=>‖actualPalmMergedPinPair ρ v z (u (k+1)) (F (k+2) (g (k+2)))-
    actualPalmMergedPinPair ρ v z (F (k+1) (u (k+1))) (g (k+2))‖
  have hEuf:∀k,Eu k≠⊤:=fun k=>ne_top_of_le_ne_top hEu (ENNReal.le_tsum (k+1))
  have hEgf:∀k,Eg k≠⊤:=fun k=>ne_top_of_le_ne_top hEg (ENNReal.le_tsum (k+2))
  have hBf:∀k,B k≠⊤:=fun k=>ne_top_of_le_ne_top hM (ENNReal.le_tsum k)
  have hMf:∀k,M k≠⊤:=by intro k;unfold M;split_ifs;exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hEuf k,hBf k⟩,hD k⟩;simpa only [add_zero] using ENNReal.add_ne_top.mpr ⟨hEuf k,hBf k⟩
  have hpbound (k:ℕ):ENNReal.ofReal ((P k)^2)≤K0*M k*Eg k:=by
    by_cases hk:N≤k
    · let s:=C*actualVacancyCutoffDelta γ c (k+2)
      have hs:=hN k hk
      change 0<s∧s≤1/4∧C*actualVacancyCutoffDelta γ c (k+1)≤√s at hs
      have hks:=hKb k (by linarith [hs.2.1]:s≤1)
      have h:=actualPalmCommonPinAdjacentCutoffProduct (k+1) (by omega) ρ v z χ1 χ2 hm1 hm2 hb1 hb2 M1 M2 γ c C ((i+1:ℕ):ℝ) s hM1 hM2 (by exact_mod_cast Nat.succ_pos i) hγ hγ1 hc hC hLip1 hLip2 le_rfl hs.2.2 hs.1 hs.2.1 (u (k+1)) (g (k+2)) (hU _) (hG _) (hEuf _) (hEgf _) K hK hks.1 hks.2 (hBf k)
      have h':P k≤2*√(B k).toReal*√(Eg k).toReal+3*√K.toReal*√(Eu k).toReal*√(Eg k).toReal:=by
        unfold P F
        rw [actualDegreeCutoffPackPos (k+1) (by omega),actualDegreeCutoffPackPos (k+2) (by omega)]
        exact h
      have hsq: (P k)^2≤(8*(B k).toReal+18*K.toReal*(Eu k).toReal)*(Eg k).toReal:=by
        have hh:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h'
        apply hh.trans
        have h1:=sq_nonneg (2*√(B k).toReal*√(Eg k).toReal-3*√K.toReal*√(Eu k).toReal*√(Eg k).toReal)
        have h2: (2*√(B k).toReal*√(Eg k).toReal)^2=4*(B k).toReal*(Eg k).toReal:=by rw [mul_pow,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg,Real.sq_sqrt ENNReal.toReal_nonneg];ring
        have h3: (3*√K.toReal*√(Eu k).toReal*√(Eg k).toReal)^2=9*K.toReal*(Eu k).toReal*(Eg k).toReal:=by rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg,Real.sq_sqrt ENNReal.toReal_nonneg,Real.sq_sqrt ENNReal.toReal_nonneg];norm_num
        nlinarith
      apply ((ENNReal.ofReal_le_ofReal hsq).trans_eq (by rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat,ENNReal.ofReal_toReal hK,ENNReal.ofReal_toReal (hBf k),ENNReal.ofReal_toReal (hEuf k),ENNReal.ofReal_toReal (hEgf k)])).trans
      unfold K0 M
      rw [if_neg (not_lt_of_ge hk),add_zero]
      calc
        _=(8*B k+18*K*Eu k)*Eg k:=rfl
        _≤(8+18*K+4*actualCommonLowParentWeight (N+1))*(Eu k+B k)*Eg k:=by
          apply mul_le_mul_right'
          rw [mul_add]
          rw [add_comm (8*B k) (18*K*Eu k)]
          exact add_le_add (mul_le_mul_right' (show 18*K≤8+18*K+4*actualCommonLowParentWeight (N+1) from le_add_self.trans le_self_add) _) (mul_le_mul_right' (show (8:ℝ≥0∞)≤8+18*K+4*actualCommonLowParentWeight (N+1) from le_self_add.trans le_self_add) _)
    · have hk':k<N:=lt_of_not_ge hk
      have h:=actualCommonPinDifferenceFullWeightedBound (k+1) (by omega) ρ v z (p (k+1)) (p (k+2)) (hp _) (hp _) (hb _) (hb _) (u (k+1)) (g (k+2)) (hU _) (hG _) (hEgf k)
      unfold P F
      rw [actualDegreeCutoffPackPos (k+1) (by omega),actualDegreeCutoffPackPos (k+2) (by omega)]
      apply h.trans
      have hK':actualCommonLowParentWeight (k+1)≤actualCommonLowParentWeight (N+1):=by unfold actualCommonLowParentWeight;gcongr
      unfold M K0
      rw [if_pos hk']
      gcongr
      · exact (mul_le_mul_left' hK' 4).trans le_add_self
      · exact le_add_self
  have hh:=ballisticFinitePairCauchy I K0 hK0 M Eg P (fun k _=>hMf k) (fun k _=>hEgf k) (fun _ _=>norm_nonneg _) (fun k _=>hpbound k)
  apply hh.trans
  have hS:(∑k∈I,M k)≤(∑'n,complexExchangeEnergy n (u n))+(∑'k:ℕ,B k)+∑k∈Finset.range N,actualDegreeDriftLogMass (k+1) ρ v (u (k+1)):=by
    unfold M
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    apply add_le_add (add_le_add ((ENNReal.sum_le_tsum _).trans (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective _)) (ENNReal.sum_le_tsum _))
    rw [←Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset (fun k hk=>Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
  exact mul_le_mul' (mul_le_mul_left' hS _) ((ENNReal.sum_le_tsum _).trans (ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h=>Nat.add_right_cancel h:Function.Injective (fun k:ℕ=>k+2)) _))

#print axioms actualCommonPinDifferenceFullWeightedBound
#print axioms actualPalmCommonPinGlobalMixedBound
end
end ASEPTwoPin
