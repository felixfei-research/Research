import ASEPActualPalmSymmetricRateTrueForm
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmGraphUnitDualSquared (ρ:ℝ) (p:Fin 4→ℝ) (f:GlobalCloudL2) (C:ℝ) (hC:0<C)
    (h:∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      actualPalmGraphEnergy a≤1→‖inner ℂ a.1 f‖<C)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure) (haE:0≤actualPalmGraphEnergy a):
    ‖inner ℂ a.1 f‖^2≤C^2*actualPalmGraphEnergy a:=by
  by_contra! hbad
  let x:=‖inner ℂ a.1 f‖
  have hx:0<x:=by
    by_contra! hh
    have hz:x=0:=le_antisymm hh (norm_nonneg _)
    rw [show ‖inner ℂ a.1 f‖=x by rfl,hz] at hbad
    exact (not_lt_of_ge (mul_nonneg (sq_nonneg C) haE)) (by linarith)
  let c:=C/x
  have hc:0<c:=div_pos hC hx
  let a':GlobalCloudL2×GlobalCloudL2:=(c:ℂ) • a
  have ha':a'∈(actualPalmCylinderGraph ρ p).topologicalClosure:=Submodule.smul_mem _ _ ha
  have hD:actualPalmGraphEnergy a'=c^2*actualPalmGraphEnergy a:=by
    unfold actualPalmGraphEnergy
    change -(inner ℂ ((c:ℂ) • a.1) ((c:ℂ) • a.2)).re=_
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]
    simp [Complex.mul_re,pow_two];ring
  have hunit:actualPalmGraphEnergy a'≤1:=by
    rw [hD]
    unfold c
    rw [div_pow,div_mul_eq_mul_div]
    exact (div_le_one (sq_pos_of_pos hx)).mpr hbad.le
  have hsmall:=h a' ha' hunit
  change ‖inner ℂ ((c:ℂ) • a.1) f‖<C at hsmall
  rw [inner_smul_left,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc] at hsmall
  change c*x<C at hsmall
  unfold c at hsmall
  rw [div_mul_cancel₀ C (ne_of_gt hx)] at hsmall
  exact (lt_irrefl _) hsmall

theorem actualPalmResidualSymmetricGraphDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    ∃C:ℝ,0<C∧∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure→
      ‖inner ℂ a.1 (actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv)‖^2≤C^2*actualPalmGraphEnergy a:=by
  obtain ⟨C,hC,H⟩:=actualPalmResidualLimitTrueAbsolute ρ hρ hρ1 p hp hpos hx hy k hv
  let s:=actualPalmSymmetricRate p
  let b:=actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv
  have hs:=actualPalmSymmetricRateNonneg p hp
  have hspos:0<∑i:Fin 4,s i:=by unfold s;rw [actualPalmSymmetricRateSum];exact hpos
  refine ⟨C,hC,?_⟩
  intro a ha
  apply actualPalmClosedGraphDualBound ρ hρ hρ1 s hs hspos b C _ a ha
  intro V g hg
  let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ p V g hg)
  have hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure:=
    (actualPalmCylinderGraph ρ p).le_topologicalClosure (Submodule.subset_span ⟨V,g,hg,rfl⟩)
  have hE:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos q hq
  have hD:=actualPalmGraphUnitDualSquared ρ p b C hC H q hq hE
  change ‖inner ℂ q.1 b‖^2≤C^2*actualPalmGraphEnergy (actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ s V g hg)
  rw [actualPalmCylinderSymmetricTrueEnergy]
  exact hD

#print axioms actualPalmGraphUnitDualSquared
#print axioms actualPalmResidualSymmetricGraphDual
end
end ASEPTwoPin
