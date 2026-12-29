import ASEPActualPalmPhysicalCutoffSelfAdjoint
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualDirectedPreserveLp (v:Site) (n:ℕ) (g:GlobalCloudL2):GlobalCloudL2:=
  actualCloudPack (actualDirectedPreserveKernel v n g) (actualDirectedPreserveKernelL2 v n g (by simpa using (lp.memℓp g).summable (by norm_num)))

theorem actualDirectedPreserveLpCommute (v:Site) (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (g:GlobalCloudL2):
    actualDirectedPreserveLp v n (actualFixedCutoffLp n hn p hp hb g)=actualFixedCutoffLp n hn p hp hb (actualDirectedPreserveLp v n g):=by
  apply lp.ext
  exact (actualDirectedPreserveKernelCutoffCommute v n hn p hp hb g _).symm

theorem actualFlatBulkSquaredCutoffZero (ρ:ℝ) (v:Site) (hv:neighbor (0,0) v) (hv0:v≠0) (n:ℕ) (hn:0<n)
    (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (g:GlobalCloudL2) (hG:∀B,B.card≠n→g B=0):
    (actualHomogeneousPureBulkPair ρ v g (actualFixedCutoffLp n hn p hp hb (actualFixedCutoffLp n hn p hp hb g))).re=0:=by
  let F:=actualFixedCutoffLp n hn p hp hb
  let K:=actualDirectedPreserveLp v n
  rw [actualFlatBulkPreservingPairKernel ρ v hv hv0 n (F (F g)) g (actualFixedCutoffLpHomogeneous n hn p hp hb (F g)) hG]
  change (-(2*(ρ:ℂ)-1)*actualCylinderCoefficientInner g (K (F (F g)))).re=0
  have hc:K (F (F g))=F (K (F g)):=actualDirectedPreserveLpCommute v n hn p hp hb (F g)
  rw [hc,actualPhysicalCutoffSelfAdjoint n hn p hp hb g (K (F g))]
  have hr:=actualDirectedPreserveInner_skew v hv hv0 n (F g) (F g)
  change actualCylinderCoefficientInner (F g) (K (F g))= -star (actualCylinderCoefficientInner (F g) (K (F g))) at hr
  have hR:=congrArg Complex.re hr
  simp only [Complex.neg_re,Complex.star_def,Complex.conj_re] at hR
  have hz:(actualCylinderCoefficientInner (F g) (K (F g))).re=0:=by linarith
  change (-(2*(ρ:ℂ)-1)*actualCylinderCoefficientInner (F g) (K (F g))).re=0
  simp [Complex.mul_re,hz]

#print axioms actualDirectedPreserveLpCommute
#print axioms actualFlatBulkSquaredCutoffZero
end
end ASEPTwoPin
