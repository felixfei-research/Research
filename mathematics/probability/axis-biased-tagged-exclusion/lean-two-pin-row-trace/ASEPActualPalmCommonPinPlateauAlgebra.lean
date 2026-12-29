import ASEPActualPalmCommonPinMergedHighChild
import ASEPActualPalmCommonPinMergedLowLegs
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualFixedHighLp (n:ℕ) (hn:0<n) (r:ℝ) (u:GlobalCloudL2):GlobalCloudL2:=
  actualCloudPack (actualPhysicalHighProjection n hn r u (actualReferenceVecL2 u))
    (actualPhysicalHighProjectionL2 n hn r u (actualReferenceVecL2 u))

theorem actualFixedHighLpComplement (n:ℕ) (hn:0<n) (r:ℝ) (u:GlobalCloudL2):
    u=actualFixedBallLp n hn r u+actualFixedHighLp n hn r u:=by
  apply lp.ext;funext B
  rw [lp.coeFn_add]
  change u B=actualPhysicalBallProjection n hn r u _ B+actualPhysicalHighProjection n hn r u _ B
  unfold actualPhysicalHighProjection
  ring

theorem actualPalmMergedPairPlateauDecomposition (ρ:ℝ) (v:Fin 2→ℝ) (z:Site)
    (u g L H M K U V X Y:GlobalCloudL2) (a b:ℝ)
    (hu:u=L+H) (hg:g=M+K) (hU:U=X+(a:ℂ) • H) (hV:V=Y+(b:ℂ) • K):
    actualPalmMergedPinPair ρ v z u V-actualPalmMergedPinPair ρ v z U g=
      actualPalmMergedPinPair ρ v z L V-actualPalmMergedPinPair ρ v z X g+
      ((b:ℂ)-(a:ℂ))*actualPalmMergedPinPair ρ v z H K+
      actualPalmMergedPinPair ρ v z H Y-(a:ℂ)*actualPalmMergedPinPair ρ v z H M:=by
  simp only [actualPalmMergedPinPairInner]
  rw [hu,hU,hg,hV]
  simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  ring

theorem actualFixedCutoffPlateauHighDecomp (n:ℕ) (hn:0<n)
    (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀z,0≤χ1 z∧χ1 z≤1) (hb2:∀z,0≤χ2 z∧χ2 z≤1)
    (γ c C R r:ℝ) (hc:0<c) (hC:0<C) (hr:C*actualVacancyCutoffDelta γ c n≤r)
    (u:GlobalCloudL2) (hU:∀B,B.card≠n→u B=0):
    let p:=actualCutoffTorusSymbol χ1 χ2 γ c C R n
    let hp:=actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
    let hb:=actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
    let F:=actualFixedCutoffLp n hn p hp hb
    let a:=actualDoubleLogCutoff χ1 χ2 γ 0 R n
    F u=F (actualFixedBallLp n hn r u)+(a:ℂ) • actualFixedHighLp n hn r u:=by
  intro p hp hb F a
  have h:=actualPalmCutPlateauRemainderEq n hn χ1 χ2 hm1 hm2 hb1 hb2 γ c C R r hc hC hr u hU
  change F u-(a:ℂ) • u=F (actualFixedBallLp n hn r u)-(a:ℂ) • actualFixedBallLp n hn r u at h
  have he:=actualFixedHighLpComplement n hn r u
  calc
    F u=F (actualFixedBallLp n hn r u)-(a:ℂ) • actualFixedBallLp n hn r u+(a:ℂ) • u:=by
      rw [←h];abel
    _=F (actualFixedBallLp n hn r u)+(a:ℂ) • actualFixedHighLp n hn r u:=by
      have hh:(a:ℂ) • u=(a:ℂ) • actualFixedBallLp n hn r u+(a:ℂ) • actualFixedHighLp n hn r u:=by
        nth_rw 1 [he]
        rw [smul_add]
      rw [hh]
      abel

#print axioms actualFixedHighLpComplement
#print axioms actualPalmMergedPairPlateauDecomposition
#print axioms actualFixedCutoffPlateauHighDecomp
end
end ASEPTwoPin
