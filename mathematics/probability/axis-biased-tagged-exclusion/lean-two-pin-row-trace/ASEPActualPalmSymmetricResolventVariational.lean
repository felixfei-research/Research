import ASEPActualPalmSymmetricResidualDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

theorem actualPalmGraphMassEnergyResolventExact (_ρ:ℝ) (_p:Fin 4→ℝ) (lam:ℝ)
    (a:GlobalCloudL2×GlobalCloudL2) (f:GlobalCloudL2) (he:(lam:ℂ) • a.1-a.2=f):
    actualPalmGraphMassEnergy lam a=(inner ℂ a.1 f).re:=by
  rw [←he,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
  unfold actualPalmGraphMassEnergy actualPalmGraphEnergy
  simp [Complex.mul_re,←Complex.ofReal_pow]
  ring

theorem actualPalmGraphRealInnerSymm (x y:GlobalCloudL2):
    (inner ℂ x y).re=(inner ℂ y x).re:=by
  have h:=congrArg Complex.re (inner_conj_symm (𝕜:=ℂ) y x)
  change (star (inner ℂ x y)).re=(inner ℂ y x).re at h
  simpa only [Complex.star_def,Complex.conj_re] using h

theorem actualPalmSymmetricVariationalDifference (ρ:ℝ) (p:Fin 4→ℝ) (lam:ℝ)
    (a g:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure)
    (hg:g∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure)
    (f:GlobalCloudL2) (he:(lam:ℂ) • a.1-a.2=f):
    actualPalmGraphMassEnergy lam (a-g)=
      (inner ℂ a.1 f).re+actualPalmGraphMassEnergy lam g-2*(inner ℂ g.1 f).re:=by
  have hac:=actualPalmSymmetricClosedGraphAdjoint ρ p a g ha hg
  have heA:=actualPalmGraphMassEnergyResolventExact ρ (actualPalmSymmetricRate p) lam a f he
  have hcross:(inner ℂ g.1 f).re=lam*(inner ℂ g.1 a.1).re-(inner ℂ g.1 a.2).re:=by
    rw [←he,inner_sub_right,inner_smul_right];simp [Complex.mul_re]
  have hnorm:‖a.1-g.1‖^2=‖a.1‖^2+‖g.1‖^2-2*(inner ℂ g.1 a.1).re:=by
    rw [norm_sub_sq (𝕜:=ℂ)]
    change ‖a.1‖^2-2*(inner ℂ a.1 g.1).re+‖g.1‖^2=_
    rw [actualPalmGraphRealInnerSymm a.1 g.1]
    ring
  have hD:actualPalmGraphEnergy (a-g)=actualPalmGraphEnergy a+actualPalmGraphEnergy g+2*(inner ℂ g.1 a.2).re:=by
    unfold actualPalmGraphEnergy
    change -(inner ℂ (a.1-g.1) (a.2-g.2)).re=_
    rw [inner_sub_left,inner_sub_right,inner_sub_right,hac]
    simp only [Complex.sub_re]
    rw [actualPalmGraphRealInnerSymm a.2 g.1]
    ring
  unfold actualPalmGraphMassEnergy at *
  change lam*‖a.1-g.1‖^2+actualPalmGraphEnergy (a-g)=_
  rw [hnorm,hD]
  nlinarith

theorem actualPalmGraphMassEnergyNonneg (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (hlam:0≤lam) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):0≤actualPalmGraphMassEnergy lam a:=
  add_nonneg (mul_nonneg hlam (sq_nonneg _)) (actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos a ha)

theorem actualPalmSymmetricResolventMonotone (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2)
    (lam mu:ℝ) (hlam:0<lam) (_hmu:0<mu) (hlm:lam≤mu)
    (a b:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure)
    (hb:b∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure)
    (heA:(lam:ℂ) • a.1-a.2=f) (heB:(mu:ℂ) • b.1-b.2=f):
    (inner ℂ b.1 f).re+(mu-lam)*‖b.1‖^2≤(inner ℂ a.1 f).re∧
    actualPalmGraphEnergy (a-b)≤(inner ℂ a.1 f).re-(inner ℂ b.1 f).re:=by
  let s:=actualPalmSymmetricRate p
  have hs:=actualPalmSymmetricRateNonneg p hp
  have hspos:0<∑i:Fin 4,s i:=by unfold s;rw [actualPalmSymmetricRateSum];exact hpos
  have h:=actualPalmSymmetricVariationalDifference ρ p lam a b ha hb f heA
  have hbE:=actualPalmGraphMassEnergyResolventExact ρ s mu b f heB
  have hN:=actualPalmGraphMassEnergyNonneg ρ hρ hρ1 s hs hspos lam hlam.le (a-b) (Submodule.sub_mem _ ha hb)
  unfold actualPalmGraphMassEnergy at h hbE hN
  have hm:0≤(mu-lam)*‖b.1‖^2:=mul_nonneg (sub_nonneg.mpr hlm) (sq_nonneg _)
  refine ⟨?_,?_⟩
  · nlinarith
  · nlinarith [mul_nonneg hlam.le (sq_nonneg ‖(a-b).1‖)]

#print axioms actualPalmGraphMassEnergyResolventExact
#print axioms actualPalmSymmetricVariationalDifference
#print axioms actualPalmSymmetricResolventMonotone
end
end ASEPTwoPin
