import ASEPActualPalmPhysicalMarkReverseNorm
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

def actualPalmPhysicalMarkMass (ρ:ℝ) (j:TaggedShiftKind) (g:GlobalCloudL2):ℝ≥0∞:=
  ∑'B:Finset Site,ENNReal.ofReal (‖actualPalmTaggedMarkOperator ρ j g B‖^2)

theorem actualPalmPhysicalMarkMassFinite (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (j:TaggedShiftKind) (g:GlobalCloudL2):
    actualPalmPhysicalMarkMass ρ j g≠⊤:=by
  unfold actualPalmPhysicalMarkMass
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (actualPalmTagMarkSummable ρ hρ hρ1 j g)]
  finiteness

theorem actualPalmPhysicalMarkAxisNorm (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (f:(actualPalmCylinderGraph ρ p).topologicalClosure) (j:TaggedShiftKind):
    let d:=min (p 0+p 1) (p 2+p 3)
    actualPalmPhysicalMarkMass ρ j f.1.1≤
      ENNReal.ofReal (2/d)*ENNReal.ofReal (‖actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos f‖^2):=by
  intro d
  let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
  have hd:0<d:=lt_min hx hy
  have hW (i:Fin 4):ENNReal.ofReal (p i)*actualPalmPhysicalMarkMass ρ (actualNearestTagKind i) f.1.1≤ENNReal.ofReal (‖G f‖^2):=by
    unfold actualPalmPhysicalMarkMass
    rw [←actualPalmTagGraphRestrictionMass ρ hρ hρ1 p hp hpos f.1 f.2 i]
    apply ENNReal.ofReal_le_ofReal
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
    exact actualLpInjectionRestrictNorm (fun B:Finset Site=>(i,Sum.inr (),B)) (by intro a b h;simpa using h) (G f)
  have hrev (j:TaggedShiftKind):actualPalmPhysicalMarkMass ρ (actualPalmReverseTagKind j) f.1.1=actualPalmPhysicalMarkMass ρ j f.1.1:=actualPalmPhysicalMarkReverseMass ρ j f.1.1
  have hhor:actualPalmPhysicalMarkMass ρ .horizontalReverse f.1.1=actualPalmPhysicalMarkMass ρ .horizontalForward f.1.1:=hrev .horizontalForward
  have hver:actualPalmPhysicalMarkMass ρ .verticalReverse f.1.1=actualPalmPhysicalMarkMass ρ .verticalForward f.1.1:=hrev .verticalForward
  have hh:ENNReal.ofReal d*actualPalmPhysicalMarkMass ρ j f.1.1≤2*ENNReal.ofReal (‖G f‖^2):=by
    cases j
    · have h0:=hW 0;have h1:=hW 1
      change ENNReal.ofReal (p 0)*actualPalmPhysicalMarkMass ρ .horizontalForward f.1.1≤_ at h0
      change ENNReal.ofReal (p 1)*actualPalmPhysicalMarkMass ρ .horizontalReverse f.1.1≤_ at h1
      rw [hhor] at h1
      apply (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (min_le_left _ _)) _).trans
      rw [ENNReal.ofReal_add (hp 0) (hp 1),add_mul,two_mul]
      exact add_le_add h0 h1
    · rw [hhor]
      have h0:=hW 0;have h1:=hW 1
      change ENNReal.ofReal (p 0)*actualPalmPhysicalMarkMass ρ .horizontalForward f.1.1≤_ at h0
      change ENNReal.ofReal (p 1)*actualPalmPhysicalMarkMass ρ .horizontalReverse f.1.1≤_ at h1
      rw [hhor] at h1
      apply (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (min_le_left _ _)) _).trans
      rw [ENNReal.ofReal_add (hp 0) (hp 1),add_mul,two_mul]
      exact add_le_add h0 h1
    · have h0:=hW 2;have h1:=hW 3
      change ENNReal.ofReal (p 2)*actualPalmPhysicalMarkMass ρ .verticalForward f.1.1≤_ at h0
      change ENNReal.ofReal (p 3)*actualPalmPhysicalMarkMass ρ .verticalReverse f.1.1≤_ at h1
      rw [hver] at h1
      apply (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _).trans
      rw [ENNReal.ofReal_add (hp 2) (hp 3),add_mul,two_mul]
      exact add_le_add h0 h1
    · rw [hver]
      have h0:=hW 2;have h1:=hW 3
      change ENNReal.ofReal (p 2)*actualPalmPhysicalMarkMass ρ .verticalForward f.1.1≤_ at h0
      change ENNReal.ofReal (p 3)*actualPalmPhysicalMarkMass ρ .verticalReverse f.1.1≤_ at h1
      rw [hver] at h1
      apply (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _).trans
      rw [ENNReal.ofReal_add (hp 2) (hp 3),add_mul,two_mul]
      exact add_le_add h0 h1
  have h:=mul_le_mul_left' hh (ENNReal.ofReal d)⁻¹
  rw [←mul_assoc,ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hd)) ENNReal.ofReal_ne_top,one_mul,←mul_assoc] at h
  have he:(ENNReal.ofReal d)⁻¹*2=ENNReal.ofReal (2/d):=by rw [mul_comm,←ENNReal.ofReal_ofNat,←div_eq_mul_inv,←ENNReal.ofReal_div_of_pos hd]
  rw [he] at h
  exact h

#print axioms actualPalmPhysicalMarkMassFinite
#print axioms actualPalmPhysicalMarkAxisNorm
end
end ASEPTwoPin
