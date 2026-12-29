import ASEPActualPalmSymmetricResolventVariational
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

def actualPalmSymmetricResidualPairAllMass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (f:GlobalCloudL2):GlobalCloudL2×GlobalCloudL2:=
  if h:0<lam then actualPalmPhysicalResolventPair ρ hρ hρ1 (actualPalmSymmetricRate p)
    (actualPalmSymmetricRateNonneg p hp) (by rw [actualPalmSymmetricRateSum];exact hpos) lam h f else 0

theorem actualPalmSymmetricResidualPairAllMassSpec (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (hlam:0<lam) (f:GlobalCloudL2):
    let a:=actualPalmSymmetricResidualPairAllMass ρ hρ hρ1 p hp hpos lam f
    a∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure∧
      (lam:ℂ) • a.1-a.2=f:=by
  unfold actualPalmSymmetricResidualPairAllMass
  rw [dif_pos hlam]
  exact actualPalmPhysicalResolventPairSpec ρ hρ hρ1 _ _ _ lam hlam f

theorem actualPalmSymmetricGraphDualMassBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (C:ℝ)
    (hC:∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure→
      ‖inner ℂ a.1 f‖^2≤C^2*actualPalmGraphEnergy a) (lam:ℝ) (hlam:0<lam):
    let a:=actualPalmSymmetricResidualPairAllMass ρ hρ hρ1 p hp hpos lam f
    0≤actualPalmGraphMassEnergy lam a∧actualPalmGraphMassEnergy lam a≤C^2:=by
  intro a
  let s:=actualPalmSymmetricRate p
  have hs:=actualPalmSymmetricRateNonneg p hp
  have hspos:0<∑i:Fin 4,s i:=by unfold s;rw [actualPalmSymmetricRateSum];exact hpos
  have ha:=actualPalmSymmetricResidualPairAllMassSpec ρ hρ hρ1 p hp hpos lam hlam f
  let M:=actualPalmGraphMassEnergy lam a
  have hM:0≤M:=actualPalmGraphMassEnergyNonneg ρ hρ hρ1 s hs hspos lam hlam.le a ha.1
  have he:M=(inner ℂ a.1 f).re:=actualPalmGraphMassEnergyResolventExact ρ s lam a f ha.2
  have hB:M≤‖inner ℂ a.1 f‖:=he.le.trans (Complex.re_le_norm _)
  have hD:actualPalmGraphEnergy a≤M:=by unfold M actualPalmGraphMassEnergy;exact le_add_of_nonneg_left (mul_nonneg hlam.le (sq_nonneg _))
  have h2:M^2≤C^2*M:=((sq_le_sq₀ hM (norm_nonneg _)).mpr hB).trans
    ((hC a ha.1).trans (mul_le_mul_of_nonneg_left hD (sq_nonneg C)))
  refine ⟨hM,?_⟩
  by_contra! hbad
  have hposM:0<M:=(sq_nonneg C).trans_lt hbad
  nlinarith [mul_pos hposM (sub_pos.mpr hbad)]

theorem actualPalmSymmetricScalarNearSup (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (C:ℝ)
    (hC:∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure→
      ‖inner ℂ a.1 f‖^2≤C^2*actualPalmGraphEnergy a) (ε:ℝ) (hε:0<ε):
    let R:=fun lam=>actualPalmSymmetricResidualPairAllMass ρ hρ hρ1 p hp hpos lam f
    let M:=fun lam=>(inner ℂ (R lam).1 f).re
    ∃r:ℝ,0<r∧∀lam mu:ℝ,0<lam→lam<r→0<mu→mu<r→|M lam-M mu|<ε:=by
  intro R M
  let S:Set ℝ:=M '' Ioi 0
  have hne:S.Nonempty:=⟨M 1,⟨1,by norm_num,rfl⟩⟩
  have hbd:BddAbove S:=by
    refine ⟨C^2,?_⟩
    intro z hz
    obtain ⟨lam,hlam,rfl⟩:=hz
    have h:=actualPalmSymmetricGraphDualMassBound ρ hρ hρ1 p hp hpos f C hC lam hlam
    have ha:=actualPalmSymmetricResidualPairAllMassSpec ρ hρ hρ1 p hp hpos lam hlam f
    change 0≤actualPalmGraphMassEnergy lam (R lam) ∧ actualPalmGraphMassEnergy lam (R lam)≤C^2 at h
    rw [actualPalmGraphMassEnergyResolventExact ρ (actualPalmSymmetricRate p) lam (R lam) f ha.2] at h
    exact h.2
  have hex:=exists_lt_of_lt_csSup hne (show sSup S-ε<sSup S by linarith)
  obtain ⟨z,hz,hnear⟩:=hex
  obtain ⟨r,hr,rfl⟩:=hz
  refine ⟨r,hr,?_⟩
  intro lam mu hlam hlr hmu hmr
  have hal:=actualPalmSymmetricResidualPairAllMassSpec ρ hρ hρ1 p hp hpos lam hlam f
  have ham:=actualPalmSymmetricResidualPairAllMassSpec ρ hρ hρ1 p hp hpos mu hmu f
  have har:=actualPalmSymmetricResidualPairAllMassSpec ρ hρ hρ1 p hp hpos r hr f
  have hl: M r≤M lam:=by
    have h:=(actualPalmSymmetricResolventMonotone ρ hρ hρ1 p hp hpos f lam r hlam hr hlr.le _ _
      hal.1 har.1 hal.2 har.2).1
    change M r+(r-lam)*‖(R r).1‖^2≤M lam at h
    linarith [mul_nonneg (sub_nonneg.mpr hlr.le) (sq_nonneg ‖(R r).1‖)]
  have hm: M r≤M mu:=by
    have h:=(actualPalmSymmetricResolventMonotone ρ hρ hρ1 p hp hpos f mu r hmu hr hmr.le _ _
      ham.1 har.1 ham.2 har.2).1
    change M r+(r-mu)*‖(R r).1‖^2≤M mu at h
    linarith [mul_nonneg (sub_nonneg.mpr hmr.le) (sq_nonneg ‖(R r).1‖)]
  have hL:M lam≤sSup S:=le_csSup hbd ⟨lam,hlam,rfl⟩
  have hM:M mu≤sSup S:=le_csSup hbd ⟨mu,hmu,rfl⟩
  rw [abs_lt];constructor <;> linarith

#print axioms actualPalmSymmetricResidualPairAllMassSpec
#print axioms actualPalmSymmetricGraphDualMassBound
#print axioms actualPalmSymmetricScalarNearSup
end
end ASEPTwoPin
