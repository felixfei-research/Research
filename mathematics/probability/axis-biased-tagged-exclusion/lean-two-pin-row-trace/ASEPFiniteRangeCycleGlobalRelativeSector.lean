import ASEPFiniteRangeCyclePlacementPointwise
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeRelativeMaskRealExpectation (W:Finset Site) (ρ:ℝ) (F:(Site→Bool)→ℝ):ℝ:=
  ∑m:({x:Site//x∈W})→Bool,actualBernoulliProductWeight ρ m*F (actualCylinderMaskExtend W m)

theorem asepFiniteRangeRelativeMaskRealExpectationEq (W:Finset Site) (ρ:ℝ) (F:(Site→Bool)→ℝ):
    asepFiniteRangeRelativeMaskRealExpectation W ρ F=(asepFiniteRangeRelativeMaskExpectation W ρ (fun η=>(F η:ℂ))).re:=by
  unfold asepFiniteRangeRelativeMaskRealExpectation asepFiniteRangeRelativeMaskExpectation
  simp only [Complex.re_sum,←Complex.ofReal_mul,Complex.ofReal_re]

theorem asepFiniteRangeRelativeExpectationSum {ι:Type*} (S:Finset ι) (W:Finset Site) (ρ:ℝ) (F:ι→ActualPalmObservable):
    (∑i∈S,asepFiniteRangeRelativeMaskExpectation W ρ (F i))=
      asepFiniteRangeRelativeMaskExpectation W ρ (fun η=>∑i∈S,F i η):=by
  unfold asepFiniteRangeRelativeMaskExpectation
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem asepFiniteRangeRelativeRealExpectationSum {ι:Type*} (S:Finset ι) (W:Finset Site) (ρ:ℝ) (F:ι→(Site→Bool)→ℝ):
    (∑i∈S,asepFiniteRangeRelativeMaskRealExpectation W ρ (F i))=
      asepFiniteRangeRelativeMaskRealExpectation W ρ (fun η=>∑i∈S,F i η):=by
  unfold asepFiniteRangeRelativeMaskRealExpectation
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem asepFiniteRangeCycleGlobalRelativeSector {ι:Type*} [Fintype ι] (e:ι≃ι):
    ∃C:ℝ,0≤C∧∀(v:ι↪Site) (hne:∀i,v i≠v (e i)) (V:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (f g:ActualPalmObservable) (hf:actualPalmObservableSupport V f) (hg:actualPalmObservableSupport V g),
    let B:=asepFiniteRangeCyclePlacements v e V
    let W:=asepFiniteRangeCyclePlacementSupport v e B V
    ‖asepFiniteRangeRelativeMaskExpectation W ρ (fun η=>∑i,asepFiniteRangeDirectionTestSum V (v (e i)-v i) g η (fun z=>star (f η)*z))‖≤
    C*Real.sqrt (asepFiniteRangeRelativeMaskRealExpectation W ρ (fun η=>∑i,asepFiniteRangeDirectionTestSum V (v (e i)-v i) f η (fun z=>‖z‖^2)))*
      Real.sqrt (asepFiniteRangeRelativeMaskRealExpectation W ρ (fun η=>∑i,asepFiniteRangeDirectionTestSum V (v (e i)-v i) g η (fun z=>‖z‖^2))):=by
  obtain ⟨C,hC,H⟩:=asepFiniteRangeCycleAllPlacementSector e
  refine ⟨C,hC,fun v hne V ρ hρ hρ1 f g hf hg=>?_⟩
  dsimp only
  let B:=asepFiniteRangeCyclePlacements v e V
  let W:=asepFiniteRangeCyclePlacementSupport v e B V
  let K:=asepFiniteRangeCycleAbsoluteSupport v B W
  have HP(b:Site) (hb:b∈B):asepFiniteRangeAbsoluteMaskExpectation K b ρ (asepFiniteRangeCyclePhysicalPairAt v e b f g)=
      asepFiniteRangeRelativeMaskExpectation W ρ (asepFiniteRangeCyclePhysicalPairAt v e b f g):=
    asepFiniteRangeAbsoluteRelativeExpectationEq K W b ρ hρ hρ1 (asepFiniteRangeCycleAbsoluteSupportRelative v B W b hb)
      _ (asepFiniteRangeCyclePlacementPairSupport v e hne B V b hb f g hf hg)
  have HE(b:Site) (hb:b∈B) (u:ActualPalmObservable) (hu:actualPalmObservableSupport V u):
    asepFiniteRangeAbsoluteMaskRealExpectation K b ρ (asepFiniteRangeCyclePhysicalEnergyAt v e b u)=
      asepFiniteRangeRelativeMaskRealExpectation W ρ (asepFiniteRangeCyclePhysicalEnergyAt v e b u):=by
    rw [asepFiniteRangeAbsoluteMaskRealExpectationEq,asepFiniteRangeRelativeMaskRealExpectationEq,
      asepFiniteRangeAbsoluteRelativeExpectationEq K W b ρ hρ hρ1 (asepFiniteRangeCycleAbsoluteSupportRelative v B W b hb) _
        (asepFiniteRangeCyclePlacementEnergySupport v e hne B V b hb u hu)]
  have H0:=H v K B (asepFiniteRangeCycleAbsoluteSupportContains v B W)
    (asepFiniteRangeCyclePlacementVertex v e V) ρ hρ.le hρ1.le f g
  rw [Finset.sum_congr rfl HP,Finset.sum_congr rfl (fun b hb=>HE b hb f hf),
    Finset.sum_congr rfl (fun b hb=>HE b hb g hg),
    asepFiniteRangeRelativeExpectationSum,asepFiniteRangeRelativeRealExpectationSum,asepFiniteRangeRelativeRealExpectationSum] at H0
  have HP0:(fun η=>∑b∈B,asepFiniteRangeCyclePhysicalPairAt v e b f g η)=
      (fun η=>∑i,asepFiniteRangeDirectionTestSum V (v (e i)-v i) g η (fun z=>star (f η)*z)):=funext (asepFiniteRangeCyclePlacementPairPointwise v e hne V f g hg)
  have HE0(u:ActualPalmObservable) (hu:actualPalmObservableSupport V u):
      (fun η=>∑b∈B,asepFiniteRangeCyclePhysicalEnergyAt v e b u η)=
      (fun η=>∑i,asepFiniteRangeDirectionTestSum V (v (e i)-v i) u η (fun z=>‖z‖^2)):=funext (asepFiniteRangeCyclePlacementEnergyPointwise v e hne V u hu)
  rw [HP0,HE0 f hf,HE0 g hg] at H0
  exact H0

#print axioms asepFiniteRangeCycleGlobalRelativeSector
end
end ASEPTwoPin
