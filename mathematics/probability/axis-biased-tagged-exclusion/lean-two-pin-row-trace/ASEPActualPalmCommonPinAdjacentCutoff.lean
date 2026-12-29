import ASEPActualPalmCommonPinTailWeights
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 2000000

theorem actualCommonPinNormOfSquare (z:ℂ) (K E:ℝ≥0∞) (hK:K≠⊤) (hE:E≠⊤)
    (h:ENNReal.ofReal (‖z‖^2)≤K*E):
    ‖z‖≤K.toReal+E.toReal:=by
  have hh:=ENNReal.toReal_mono (ENNReal.mul_ne_top hK hE) h
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul] at hh
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  exact hh.trans (by nlinarith [sq_nonneg K.toReal,sq_nonneg E.toReal,show 0≤K.toReal*E.toReal by positivity])

theorem actualCommonPinEnergyProductNorm (z:ℂ) (K E F:ℝ≥0∞) (hK:K≠⊤) (hE:E≠⊤) (hF:F≠⊤)
    (h:ENNReal.ofReal (‖z‖^2)≤K*E*F):
    ‖z‖≤√K.toReal*(E.toReal+F.toReal):=by
  have hh:=ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK hE) hF) h
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_mul] at hh
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg,mul_assoc] at *
  exact hh.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg E.toReal,sq_nonneg F.toReal,show 0≤E.toReal*F.toReal by positivity]) ENNReal.toReal_nonneg)

theorem actualPalmCommonPinAdjacentCutoff (n:ℕ) (hn:0<n) (ρ:ℝ) (v:Fin 2→ℝ) (z:Site)
    (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀z,0≤χ1 z∧χ1 z≤1) (hb2:∀z,0≤χ2 z∧χ2 z≤1)
    (M1 M2 γ c C R s:ℝ) (hM1:0≤M1) (hM2:0≤M2) (hR:1≤R)
    (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (hs:C*actualVacancyCutoffDelta γ c (n+1)≤s) (hr:C*actualVacancyCutoffDelta γ c n≤√s)
    (hs0:0<s) (hs1:s≤1/4)
    (u g:GlobalCloudL2) (hU:∀B,B.card≠n→u B=0) (hG:∀B,B.card≠n+1→g B=0)
    (hEu:complexExchangeEnergy n u≠⊤) (hEg:complexExchangeEnergy (n+1) g≠⊤)
    (K:ℝ≥0∞) (hK:K≠⊤)
    (hHH:4*ENNReal.ofReal ((M1+M2)^2)*actualCommonHighChildWeight n s ρ v/(n:ℝ≥0∞)^2≤K)
    (hS:actualCommonSeparatedWeight n s ρ v≤K)
    (hB:actualCommonLowParentWeight n*actualCommonLowRadiusMass n hn (√s) ρ v u (actualReferenceVecL2 u)≠⊤):
    let p:=fun m=>actualCutoffTorusSymbol χ1 χ2 γ c C R m
    let hp:=fun m=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R m
    let hb:=fun m=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R m
    let U:=actualFixedCutoffLp n hn (p n) (hp n) (hb n) u
    let V:=actualFixedCutoffLp (n+1) (by omega) (p (n+1)) (hp (n+1)) (hb (n+1)) g
    let B:=actualCommonLowParentWeight n*actualCommonLowRadiusMass n hn (√s) ρ v u (actualReferenceVecL2 u)
    ‖actualPalmMergedPinPair ρ v z u V-actualPalmMergedPinPair ρ v z U g‖≤
      2*(B.toReal+(complexExchangeEnergy (n+1) g).toReal)+3*√K.toReal*((complexExchangeEnergy n u).toReal+(complexExchangeEnergy (n+1) g).toReal):=by
  intro p hp hb U V B
  let Eu:=complexExchangeEnergy n u
  let Eg:=complexExchangeEnergy (n+1) g
  let F:=actualFixedCutoffLp n hn (p n) (hp n) (hb n)
  let G:=actualFixedCutoffLp (n+1) (by omega) (p (n+1)) (hp (n+1)) (hb (n+1))
  let L:=actualFixedBallLp n hn (√s) u
  let H:=actualFixedHighLp n hn (√s) u
  let M:=actualFixedBallLp (n+1) (by omega) s g
  let J:=actualFixedHighLp (n+1) (by omega) s g
  let a:=actualDoubleLogCutoff χ1 χ2 γ 0 R n
  let b:=actualDoubleLogCutoff χ1 χ2 γ 0 R (n+1)
  let P:=actualPalmMergedPinPair ρ v z
  have hUdecomp:U=F L+(a:ℂ) • H:=actualFixedCutoffPlateauHighDecomp n hn χ1 χ2 hm1 hm2 hb1 hb2 γ c C R (√s) hc hC hr u hU
  have hVdecomp:V=G M+(b:ℂ) • J:=actualFixedCutoffPlateauHighDecomp (n+1) (by omega) χ1 χ2 hm1 hm2 hb1 hb2 γ c C R s hc hC hs g hG
  have he:=actualPalmMergedPairPlateauDecomposition ρ v z u g L H M J U V (F L) (G M) a b
    (actualFixedHighLpComplement n hn (√s) u) (actualFixedHighLpComplement (n+1) (by omega) s g) hUdecomp hVdecomp
  have ha:‖(a:ℂ)‖≤1:=by simpa [actualDoubleLogPlateauScalar,a,hn.ne'] using actualDoubleLogPlateauScalar_bound χ1 χ2 hb1 hb2 γ R n
  have hF:complexExchangeEnergy n (F u)≤Eu:=actualFixedCutoffLpEnergy n hn _ _ _ u
  have hV:complexExchangeEnergy (n+1) V≤Eg:=actualFixedCutoffLpEnergy (n+1) (by omega) _ _ _ g
  have hVhom:∀B,B.card≠n+1→V B=0:=actualFixedCutoffLpHomogeneous _ _ _ _ _ g
  have hL:ENNReal.ofReal (‖P L V‖^2)≤B*Eg:=
    (actualPalmMergedPinLowParent n hn (√s) ρ v z u V hVhom (ne_top_of_le_ne_top hEg hV)).trans
      (mul_le_mul_left' hV _)
  have hFL:ENNReal.ofReal (‖P (F L) g‖^2)≤B*Eg:=by
    have hcomm:actualFixedBallLp n hn (√s) (F u)=F L:=actualFixedCutoffBallCommute n hn (√s) _ _ _ u
    rw [←hcomm]
    apply (actualPalmMergedPinLowParent n hn (√s) ρ v z (F u) g hG hEg).trans
    have hh:=actualCommonLowRadiusMassBoundedCutoff n hn (√s) ρ v (p n) (hp n) (hb n) u (actualReferenceVecL2 u)
    exact mul_le_mul_right' (mul_le_mul_left' hh _) _
  have hsep1:ENNReal.ofReal (‖P H (G M)‖^2)≤K*Eu*Eg:=by
    have hcomm:actualFixedBallLp (n+1) (by omega) s (G g)=G M:=actualFixedCutoffBallCommute (n+1) (by omega) s _ _ _ g
    rw [←hcomm]
    apply (actualPalmMergedPinSeparated n hn s ρ hs0 hs1 v z u (G g) hU (ne_top_of_le_ne_top hEg hV)).trans
    exact mul_le_mul' (mul_le_mul_right' hS _) hV
  have hsep2:ENNReal.ofReal (‖P H M‖^2)≤K*Eu*Eg:=
    (actualPalmMergedPinSeparated n hn s ρ hs0 hs1 v z u g hU hEg).trans
      (mul_le_mul_right' (mul_le_mul_right' hS _) _)
  have hHE:complexExchangeEnergy n H≤4*Eu:=actualHighProjectionEnergyBound n hn (√s) u (actualReferenceVecL2 u)
  have hHhom:∀ B,B.card≠n→H B=0:=by
    intro X hX
    change actualPhysicalHighProjection n hn (√s) u _ X=0
    unfold actualPhysicalHighProjection
    rw [hU X hX,actualPhysicalBallProjection_homogeneous _ _ _ _ _ X hX,sub_self]
  have hh:=actualPalmMergedPinHighChild n s ρ hs0 v z H g hHhom hG (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hEu) hHE) hEg
  have hh':ENNReal.ofReal (‖P H J‖^2)≤actualCommonHighChildWeight n s ρ v*(4*Eu)*Eg:=
    hh.trans (mul_le_mul_right' (mul_le_mul_left' hHE _) _)
  have hd:‖(b:ℂ)-(a:ℂ)‖≤(M1+M2)/(R*((n:ℝ)+1)):=by
    rw [norm_sub_rev]
    exact actualCutoffPlateauDifference χ1 χ2 M1 M2 γ R (by linarith) hM1 hM2 hγ.le hγ1 hb1 hb2 hLip1 hLip2 n
  have hmul:‖(b:ℂ)-(a:ℂ)‖*(n:ℝ)≤M1+M2:=by
    have hd':=(le_div_iff₀ (by positivity:0<R*((n:ℝ)+1))).1 hd
    have hR':(n:ℝ)≤R*((n:ℝ)+1):=by nlinarith [mul_nonneg (show 0≤R-1 by linarith) (show 0≤(n:ℝ) by positivity)]
    exact (mul_le_mul_of_nonneg_left hR' (norm_nonneg _)).trans hd'
  have hn0:((n:ℝ≥0∞)^2)≠0:=by positivity
  have hnfin:((n:ℝ≥0∞)^2)≠⊤:=by finiteness
  have hsq:ENNReal.ofReal (‖(b:ℂ)-(a:ℂ)‖^2)*(n:ℝ≥0∞)^2≤ENNReal.ofReal ((M1+M2)^2):=by
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [←mul_pow]
    exact (sq_le_sq₀ (by positivity) (by positivity)).2 hmul
  have hdiv:ENNReal.ofReal (‖(b:ℂ)-(a:ℂ)‖^2)≤ENNReal.ofReal ((M1+M2)^2)/(n:ℝ≥0∞)^2:=
    (ENNReal.le_div_iff_mul_le (Or.inl hn0) (Or.inl hnfin)).2 hsq
  have hHP:ENNReal.ofReal (‖((b:ℂ)-(a:ℂ))*P H J‖^2)≤K*Eu*Eg:=by
    rw [norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
    apply (mul_le_mul' hdiv hh').trans
    calc
      _=(4*ENNReal.ofReal ((M1+M2)^2)*actualCommonHighChildWeight n s ρ v/(n:ℝ≥0∞)^2)*Eu*Eg:=by
        simp only [div_eq_mul_inv];ring
      _≤_:=mul_le_mul_right' (mul_le_mul_right' hHH _) _
  have h1:=actualCommonPinNormOfSquare _ B Eg hB hEg hL
  have h2:=actualCommonPinNormOfSquare _ B Eg hB hEg hFL
  have h3:=actualCommonPinEnergyProductNorm _ K Eu Eg hK hEu hEg hHP
  have h4:=actualCommonPinEnergyProductNorm _ K Eu Eg hK hEu hEg hsep1
  have h5:=actualCommonPinEnergyProductNorm _ K Eu Eg hK hEu hEg hsep2
  have h5':‖(a:ℂ)*P H M‖≤√K.toReal*(Eu.toReal+Eg.toReal):=by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans h5
  change ‖P u V-P U g‖≤_
  rw [he]
  have hnorm:= (norm_sub_le (P L V-P (F L) g+((b:ℂ)-(a:ℂ))*P H J+P H (G M)) ((a:ℂ)*P H M)).trans
      (add_le_add_right (norm_add_le _ _) _)
  have hn1:=norm_add_le (P L V-P (F L) g) (((b:ℂ)-(a:ℂ))*P H J)
  have hn2:=norm_sub_le (P L V) (P (F L) g)
  linarith

#print axioms actualPalmCommonPinAdjacentCutoff
end
end ASEPTwoPin
