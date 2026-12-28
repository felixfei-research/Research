import ASEPActualPalmPhysicalExchangeCoeffBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmCylinderGraphFirstSupport (ρ:ℝ) (p:Fin 4→ℝ) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈actualPalmCylinderGraph ρ p):
    ∃V:Finset Site,∀B,¬B⊆V→a.1 B=0:=by
  unfold actualPalmCylinderGraph at ha
  induction ha using Submodule.span_induction with
  | mem a ha=>
    obtain ⟨V,g,hG,rfl⟩:=ha
    exact ⟨V,hG⟩
  | zero=>exact ⟨∅,by simp⟩
  | add a b ha hb iha ihb=>
    obtain ⟨V,hV⟩:=iha
    obtain ⟨W,hW⟩:=ihb
    refine ⟨V∪W,?_⟩
    intro B hB
    change a.1 B+b.1 B=0
    rw [hV B (fun h=>hB (h.trans Finset.subset_union_left)),hW B (fun h=>hB (h.trans Finset.subset_union_right)),zero_add]
  | smul c a ha ih=>
    obtain ⟨V,hV⟩:=ih
    refine ⟨V,?_⟩
    intro B hB
    change c*a.1 B=0
    rw [hV B hB,mul_zero]

theorem actualPalmCylinderGraphExactPair (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈actualPalmCylinderGraph ρ p):
    ∃(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0),
      a=(actualPalmCylinderLp V g hG,actualPalmCylinderGeneratorLp ρ p V g hG):=by
  obtain ⟨V,hV⟩:=actualPalmCylinderGraphFirstSupport ρ p a ha
  let g:Finset Site→ℂ:=a.1
  have h1:a.1=actualPalmCylinderLp V g hV:=by apply lp.ext;rfl
  let S:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos
  have hcore:=actualPalmSuppliedSemigroupCore ρ hρ.le hρ1.le p S
  have hc:= (actualPalmCylinderGraph ρ p).le_topologicalClosure ha
  rw [hcore] at hc
  have hd:HasDerivWithinAt (fun t=>S.P t a.1) a.2 (Ici 0) 0:=
    (actualPalmIntegralGeneratorGraphDerivative S.P S.contract S.identity S.semigroup S.strongContinuous a).mp hc
  rw [h1] at hd
  have hd2:=S.cylinderFirstJump V g hV
  have h2:a.2=actualPalmCylinderGeneratorLp ρ p V g hV:=
    (hd.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans (hd2.derivWithin (uniqueDiffWithinAt_Ici 0))
  exact ⟨V,g,hV,Prod.ext h1 h2⟩

theorem actualPalmClosedGraphExchangeBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (i:Fin 4) (x:Site) (hx:x≠0) (hy:x+actualPalmDirection (actualNearestTagKind i)≠0) (B:Finset Site):
    p i*‖a.1 (swapSet (squeezeSite x) (squeezeSite (x+actualPalmDirection (actualNearestTagKind i))) B)-a.1 B‖^2≤
      -8*(inner ℂ a.1 a.2).re:=by
  let C:=swapSet (squeezeSite x) (squeezeSite (x+actualPalmDirection (actualNearestTagKind i))) B
  let K:Set (GlobalCloudL2×GlobalCloudL2):={a|p i*‖a.1 C-a.1 B‖^2≤ -8*(inner ℂ a.1 a.2).re}
  have hclosed:IsClosed K:=by
    apply isClosed_le
    · exact continuous_const.mul ((((actualPalmL2CoeffEval C).continuous.comp continuous_fst).sub
        ((actualPalmL2CoeffEval B).continuous.comp continuous_fst)).norm.pow 2)
    · exact continuous_const.mul (Complex.continuous_re.comp (continuous_fst.inner continuous_snd))
  have hsub:(↑(actualPalmCylinderGraph ρ p):Set (GlobalCloudL2×GlobalCloudL2))⊆K:=by
    intro q hq
    obtain ⟨V,g,hG,rfl⟩:=actualPalmCylinderGraphExactPair ρ hρ hρ1 p hp hpos q hq
    exact actualPalmPhysicalExchangeCoeffBound ρ hρ hρ1 p hp V g hG i x hx hy B
  exact closure_minimal hsub hclosed (by simpa only [←Submodule.topologicalClosure_coe] using ha)

#print axioms actualPalmCylinderGraphExactPair
#print axioms actualPalmClosedGraphExchangeBound
end
end ASEPTwoPin
