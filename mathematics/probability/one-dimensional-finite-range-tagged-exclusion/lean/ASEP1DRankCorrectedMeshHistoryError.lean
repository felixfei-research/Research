import ASEP1DLineCylinderInterval
import ASEP1DRankCorrectedHistoryIntegral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3500000
def actualRankCorrectedMesh (S:Finset ℤ) (F:LineCylinderSpace) (s t:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  ∑i∈Finset.range (n+1),(actualRankCorrectedStep S F a (rankMeshTime s (rankMeshWidth s t n) i) (rankMeshWidth s t n))^2
theorem actualRankCorrectedMesh_history_error (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1) (C:ℝ) (hC:∀η,|F.1 η|≤C)
    (G:LineCylinderSpace) (hG:G=rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF)
    (K:ℝ) (hK:∀η,|(lineGeneratorLinear true S hS p hp L hL hZ G).1 η|≤K)
    (s t:NNReal) (hst:s<t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:B∈asepFiniteRangeMarkedPastEvents (embeddedSupport S) s) (n:ℕ) (hsmall:(8*(∑z∈S,p z))*(rankMeshWidth s t n:ℝ)≤1/2):
    |(∫a in B,actualRankCorrectedMesh S F s t n a∂pathLaw S ρ hρ hρ1 p hp)-
      (∫a in B,lineCylinderInterval true S G s t a∂pathLaw S ρ hρ hρ1 p hp)|≤
      ((n+1:ℕ):ℝ)*(rankMeshWidth s t n:ℝ)^2*(rankCorrectedTaylorConstant S p (lineCylinderWindow R) C+K):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let d:=rankMeshWidth s t n
  let τ:=rankMeshTime s d
  have hd:0<d:=rankMeshWidth_pos s t hst n
  have hs:∀i,s≤τ i:=fun i=>by unfold τ rankMeshTime;exact le_add_of_nonneg_right (zero_le _)
  have hsucc:∀i,τ i≤τ (i+1):=fun i=>by unfold τ;rw [rankMeshTime_succ];exact le_add_of_nonneg_right (zero_le _)
  have he:(lineCylinderInterval true S G s t)=(fun a=>∑i∈Finset.range (n+1),lineCylinderInterval true S G (τ i) (τ (i+1)) a):=by
    funext a;symm;rw [lineCylinderInterval_meshSum true S G a s d (n+1),rankMeshTime_end s t hst.le n]
  rw [he]
  unfold actualRankCorrectedMesh
  rw [integral_finset_sum _ (fun i _=>(actualRankCorrectedStep_square_integrable S ρ hρ hρ1 p hp F (τ i) d).integrableOn),
    integral_finset_sum _ (fun i _=>(lineCylinderInterval_integrable true S ρ hρ hρ1 p hp G (τ i) (τ (i+1)) (hsucc i)).integrableOn),
    ←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑i∈Finset.range (n+1),(d:ℝ)^2*(rankCorrectedTaylorConstant S p (lineCylinderWindow R) C+K):=by
      apply Finset.sum_le_sum;intro i hi
      have hBi:=asepFiniteRangeMarkedPastEventsMono (embeddedSupport S) (hs i) hB
      have hBi':@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) (τ i)) B:=
        MeasurableSpace.measurableSet_generateFrom hBi
      have H1:=actualRankCorrectedStep_history_coefficient S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF C hC (τ i) d hd hsmall B hBi
      have H2:=lineCylinder_history_integral_error true S hS ρ hρ hρ1 p hp hpos L hL hZ G K hK (τ i) d B hBi'
      have hstep:τ (i+1)=τ i+d:=rankMeshTime_succ s d i
      rw [hstep]
      let A:=∫a in B,(actualRankCorrectedStep S F a (τ i) d)^2∂μ
      let Q:=∫a in B,(d:ℝ)*G.1 (lineObserved true S a (τ i))∂μ
      let E:=∫a in B,lineCylinderInterval true S G (τ i) (τ i+d) a∂μ
      change |A-E|≤_
      have h1:|A-Q|≤rankCorrectedTaylorConstant S p (lineCylinderWindow R) C*(d:ℝ)^2:=by unfold Q;rw [hG];exact H1
      have h2:|E-Q|≤K*(d:ℝ)^2:=H2
      calc
        _=|(A-Q)+(-(E-Q))|:=by congr 1;ring
        _≤|A-Q|+|E-Q|:=by rw [←abs_neg (E-Q)];exact abs_add_le _ _
        _≤_:=by
          have h:=add_le_add h1 h2
          apply h.trans_eq
          ring
    _=_:=by simp [nsmul_eq_mul,d,mul_assoc]
#print axioms actualRankCorrectedMesh_history_error
end
end ASEP1D
