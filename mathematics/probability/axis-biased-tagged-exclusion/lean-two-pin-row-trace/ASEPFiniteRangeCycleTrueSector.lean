import ASEPFiniteRangeCycleDirectionTruePairEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeCycleTrueCylinderSector {ι:Type*} [Fintype ι]
    (v:ι↪Site) (e:ι≃ι) (hne:∀i,v i≠v (e i)) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤):
    ∃C:ℝ,0≤C∧∀(V:Finset Site) (f g:Finset Site→ℂ) (hf:∀B,¬B⊆V→f B=0) (hg:∀B,¬B⊆V→g B=0),
    ‖∑i,inner ℂ (actualPalmCylinderLp V f hf)
      (asepFiniteRangeCylinderGeneratorLp ρ {v (e i)-v i} (fun _=>1) V g hg)‖≤
      C*Real.sqrt (asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p V f hf)*
        Real.sqrt (asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p V g hg):=by
  obtain ⟨C,hC,H⟩:=asepFiniteRangeCycleGlobalRelativeSector e
  have hz(i:ι):v (e i)-v i≠0:=sub_ne_zero.mpr (hne i).symm
  have hcomp(i:ι):∃K:ℝ,0≤K∧∀(V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0),
    asepFiniteRangeTrueCylinderPhysicalEnergy ρ {v (e i)-v i} (fun _=>1) V g hg≤
      K*asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p V g hg:=
    asepFiniteRangeGlobalTruePhysicalFormComparison ρ hρ hρ1 S {v (e i)-v i} hS (by simpa using hz i)
      p (fun _=>1) hp (fun _=>zero_le_one) hpos hgen
  let K:=fun i=>(hcomp i).choose
  let K0:=∑i,K i
  have hK(i:ι):0≤K i:=(hcomp i).choose_spec.1
  have hK0:0≤K0:=Finset.sum_nonneg fun i _=>hK i
  refine ⟨C*K0,mul_nonneg hC hK0,fun V f g hf hg=>?_⟩
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V f
  let G:=actualCylinderEval ρ s V g
  let W:=asepFiniteRangeCyclePlacementSupport v e (asepFiniteRangeCyclePlacements v e V) V
  have H0:=H v hne V ρ hρ hρ1 F G (actualPalmCylinderEvalObservableSupport ρ s V f) (actualPalmCylinderEvalObservableSupport ρ s V g)
  dsimp only at H0
  rw [←asepFiniteRangeRelativeExpectationSum,←asepFiniteRangeRelativeRealExpectationSum,←asepFiniteRangeRelativeRealExpectationSum] at H0
  have HP: (∑i,asepFiniteRangeRelativeMaskExpectation W ρ (fun η=>asepFiniteRangeDirectionTestSum V (v (e i)-v i) G η (fun a=>star (F η)*a)))=
      ∑i,inner ℂ (actualPalmCylinderLp V f hf) (asepFiniteRangeCylinderGeneratorLp ρ {v (e i)-v i} (fun _=>1) V g hg):=
    Finset.sum_congr rfl (fun i _=>asepFiniteRangeCycleDirectionTruePair v e V ρ hρ hρ1 f g hf hg i)
  have HE(u:Finset Site→ℂ) (hu:∀B,¬B⊆V→u B=0):
      (∑i,asepFiniteRangeRelativeMaskRealExpectation W ρ (fun η=>asepFiniteRangeDirectionTestSum V (v (e i)-v i) (actualCylinderEval ρ s V u) η (fun a=>‖a‖^2)))=
        ∑i,asepFiniteRangeTrueCylinderPhysicalEnergy ρ {v (e i)-v i} (fun _=>1) V u hu:=
    Finset.sum_congr rfl (fun i _=>asepFiniteRangeCycleDirectionTrueEnergy v e V ρ hρ hρ1 u hu i (hz i))
  rw [HP,HE f hf,HE g hg] at H0
  have hE(u:Finset Site→ℂ) (hu:∀B,¬B⊆V→u B=0):
      (∑i,asepFiniteRangeTrueCylinderPhysicalEnergy ρ {v (e i)-v i} (fun _=>1) V u hu)≤
        K0*asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p V u hu:=by
    unfold K0
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _=>(hcomp i).choose_spec.2 V u hu
  calc
    _≤_:=H0
    _≤C*Real.sqrt (K0*asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p V f hf)*
      Real.sqrt (K0*asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p V g hg):=by
      gcongr <;> exact hE _ _
    _=_:=by
      rw [Real.sqrt_mul hK0,Real.sqrt_mul hK0]
      calc
        _=C*(Real.sqrt K0)^2*Real.sqrt (asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p V f hf)*
          Real.sqrt (asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p V g hg):=by ring
        _=_:=by rw [Real.sq_sqrt hK0]

#print axioms asepFiniteRangeCycleTrueCylinderSector
end
end ASEPTwoPin
