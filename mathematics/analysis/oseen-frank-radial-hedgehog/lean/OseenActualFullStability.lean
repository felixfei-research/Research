import OseenActualVariationH1
open MeasureTheory Filter Set Metric Function
noncomputable section
namespace OseenStability
open OseenRecovery

def Admissible (u:V→V) (J:V→M):Prop :=
    H1Data u J ∧ (∀ᵐ x ∂volume.restrict Ball,vdot (u x) (u x)=1) ∧
    ordinaryH10 (differenceField u radialCartesian) (differenceJet J radialGradient)

def physicalEnergyCurve (k:V) (v:V→V) (t:ℝ):ℝ :=
    frankEnergy (actualVariation v t) (actualVariationJet v t) k

def StrictLinearStable (k:V):Prop :=
    (∀ v:V→V,∀ J:V→M,ordinaryH10 v J→(∀ᵐ x ∂volume,dot (radial x) (v x)=0)→
      (¬v=ᵐ[volume]0)→0<QH k v J) ∧
    (∀ v:V→V,smoothBallCore v→tangentCore v→
      (∀ t,Admissible (actualVariation v t) (actualVariationJet v t)) ∧
      HasDerivAt (physicalEnergyCurve k v) 0 0 ∧
      HasDerivAt (deriv (physicalEnergyCurve k v)) (2*QH k v (jet v)) 0)

theorem variation_admissible (v:V→V) (h:smoothBallCore v) (ht:tangentCore v) (t:ℝ):
    Admissible (actualVariation v t) (actualVariationJet v t) := by
  refine ⟨variation_original_H1 v h ht t,?_,variation_actual_trace v h t⟩
  filter_upwards [nonzeroAEBall] with x hx
  exact variation_unit v ht t x hx

theorem actual_full_linear_stability (k:V) (hk:∀ i,0<k i) (hm:0<stabilityMargin k):
    StrictLinearStable k := by
  constructor
  · exact ordinaryH10_strict_stability k hk hm
  · intro v h ht
    refine ⟨variation_admissible v h ht,?_ ,?_⟩
    · have he:physicalEnergyCurve k v=fun t=>16*Real.pi*k 0+energyDifference k v t :=
        funext (original_ball_energy_identity k v h.1 h.2.1 h.2.2)
      rw [he]
      simpa using (actual_energy_firstVariation k v ht h.2.1).const_add (16*Real.pi*k 0)
    · have he:physicalEnergyCurve k v=fun t=>16*Real.pi*k 0+energyDifference k v t :=
        funext (original_ball_energy_identity k v h.1 h.2.1 h.2.2)
      have hd:deriv (physicalEnergyCurve k v)=deriv (energyDifference k v) := by
        funext t
        rw [he,deriv_const_add]
      rw [hd]
      exact actual_energy_secondVariation k v ht h.2.1

#print axioms actual_full_linear_stability
end OseenStability
