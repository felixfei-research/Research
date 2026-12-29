import ASEPActualPalmFourierGapBallisticEquation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualPalmGraphSkewRemainderPair (ρ:ℝ) (v:Fin 2→ℝ) (a f:GlobalCloudL2×GlobalCloudL2):ℂ:=
  inner ℂ a.1 f.2-actualPalmGraphSymmetricPair a f-inner ℂ a.1 (actualPalmMergedOrdinaryDriftCloud ρ v f.1)

theorem actualPalmFourierGapBallisticProjectedIdentity (D:Finset ℕ) (m:ℕ) (δ:ℝ) (hm:∀k∈D,k+1≤m)
    (lam T q α ρ:ℝ) (hlam:0<lam) (hT:1≤T) (hα:0<α) (hq:0≤q)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (hTC:∀k:ℕ,actualPalmReferenceUpperConstant p*((k+2:ℕ):ℝ≥0∞)≤ENNReal.ofReal (T*((k:ℝ)+2)/4))
    (v:Fin 2→ℝ) (f:GlobalCloudL2×GlobalCloudL2) (hf:f∈(actualPalmDegreeGraph ρ p m).topologicalClosure)
    (hGap:f.1∈actualPalmFiniteFourierGapSubmodule m δ) (source:GlobalCloudL2)
    (hEq:∀g∈actualPalmFiniteFourierGapSubmodule m δ,(lam:ℂ)*inner ℂ g f.1-inner ℂ g f.2=inner ℂ g source):
    let u:=fun n=>actualCloudDegreeLpRestriction f.1 n
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let H:=fun k:ℕ=>actualBallisticTestCloud (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
    let Z:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
    ∃ a∈(actualPalmDegreeGraph ρ p m).topologicalClosure,a.1=actualFiniteHomogeneousTestSum D H ∧
      a.1∈actualPalmFiniteFourierGapSubmodule m δ∧
      ENNReal.ofReal lam*ENNReal.ofReal (‖a.1‖^2)+ENNReal.ofReal (-(inner ℂ a.1 a.2).re)≤
        ENNReal.ofReal (((actualBallisticDriftBound ρ v)^α)^2)*(∑k∈D,Z k)∧
      (∑k∈D,(Z k).toReal)=(inner ℂ a.1 source+actualPalmGraphSymmetricPair a f+
          actualPalmGraphSkewRemainderPair ρ v a f).re:=by
  intro u x t w ht H Z
  obtain ⟨a,ha,he,hE⟩:=actualPalmBallisticFiniteTestGraphEnergyBound D m hm lam T q α ρ hlam hT hα hq hρ hρ1 p hp hpos hTC v f.1
  have hGapA:a.1∈actualPalmFiniteFourierGapSubmodule m δ:=by
    rw [he]
    exact actualPalmFiniteFourierGapBallisticTestMem D m hm δ lam T q α ρ hlam hT hα v f.1 hGap
  refine ⟨a,ha,he,hGapA,hE,?_⟩
  have h:=actualBallisticFiniteTestExactLinearPair D lam T q α ρ hlam hT hα v f.1
  change (inner ℂ (actualFiniteHomogeneousTestSum D H) ((lam:ℂ) • f.1)).re=0∧
    (inner ℂ (actualFiniteHomogeneousTestSum D H) (-actualPalmMergedOrdinaryDriftCloud ρ v f.1)).re=∑k∈D,(Z k).toReal at h
  rw [←he,inner_smul_right,inner_neg_right,Complex.neg_re] at h
  have hW:=congrArg Complex.re (hEq a.1 hGapA)
  simp only [Complex.sub_re,h.1,zero_sub] at hW
  unfold actualPalmGraphSkewRemainderPair
  rw [show inner ℂ a.1 source+actualPalmGraphSymmetricPair a f+
    (inner ℂ a.1 f.2-actualPalmGraphSymmetricPair a f-inner ℂ a.1 (actualPalmMergedOrdinaryDriftCloud ρ v f.1))=
    inner ℂ a.1 source+inner ℂ a.1 f.2-inner ℂ a.1 (actualPalmMergedOrdinaryDriftCloud ρ v f.1) by ring]
  simp only [Complex.add_re,Complex.sub_re]
  linarith [h.2]

#print axioms actualPalmFourierGapBallisticProjectedIdentity
end
end ASEPTwoPin
