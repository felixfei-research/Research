import ASEPActualUnmaskedPinDifference
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def pinDifference (a b:Site) (g:Finset Site→ℂ) (B:Finset Site):ℂ:=pinSlice a g B-pinSlice b g B

theorem pinDifference_l2 (a b:Site) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖pinDifference a b g B‖^2:=actualL2_sub _ _ (pinSlice_l2 g a hg) (pinSlice_l2 g b hg)

theorem pinDifference_decomposition_sub (a b:Site) (g:Finset Site→ℂ):
    pinDifference a b g=fun B=>unmaskedPinDifference a b g B-(maskedPinSlice b a g B-maskedPinSlice a b g B):=by
  funext B
  unfold pinDifference
  rw [pinDifference_decomposition]
  ring

theorem homogeneousSqMass_sub (n:ℕ) (f g:Finset Site→ℂ):
    homogeneousSqMass n (fun B=>f B-g B)≤2*(homogeneousSqMass n f+homogeneousSqMass n g):=by
  unfold homogeneousSqMass
  rw [←ENNReal.tsum_add,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro B
  split_ifs with h
  · have hh:‖f B-g B‖^2≤(‖f B‖+‖g B‖)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (norm_sub_le _ _)
    rw [←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg (‖f B‖-‖g B‖)]
  · simp

theorem actualLowParentPinDifference (m:ℕ) (hm:0<m) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1)
    (a b:Site) (hab:neighbor a b) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (hcard:∀ B,B.card≠m+1→g B=0):
    homogeneousSqMass m (actualPhysicalBallProjection m hm δ (pinDifference a b g) (pinDifference_l2 a b g hg))≤
      (2+96*(m:ℝ≥0∞)^2*ENNReal.ofReal (δ^2))*complexExchangeEnergy (m+1) g:=by
  let u:=unmaskedPinDifference a b g
  let A:=maskedPinSlice a b g
  let B:=maskedPinSlice b a g
  let hu:=unmaskedPinDifference_l2 a b g hg
  let hA:=maskedPinSlice_l2 a b g hg
  let hB:=maskedPinSlice_l2 b a g hg
  have he:actualPhysicalBallProjection m hm δ (pinDifference a b g) (pinDifference_l2 a b g hg)=
      fun C=>actualPhysicalBallProjection m hm δ u hu C-
        (actualPhysicalBallProjection m hm δ B hB C-actualPhysicalBallProjection m hm δ A hA C):=by
    have h:=pinDifference_decomposition_sub a b g
    have hh:pinDifference a b g=(fun C=>u C-(B C-A C)):=h
    have hproj:actualPhysicalBallProjection m hm δ (pinDifference a b g) (pinDifference_l2 a b g hg)=actualPhysicalBallProjection m hm δ (fun C=>u C-(B C-A C)) (actualL2_sub _ _ hu (actualL2_sub _ _ hB hA)):=by
      congr 1
    rw [hproj,actualPhysicalBallProjection_sub m hm δ u (fun C=>B C-A C) hu (actualL2_sub _ _ hB hA),actualPhysicalBallProjection_sub m hm δ B A hB hA]
  rw [he]
  have h1:=homogeneousSqMass_sub m (actualPhysicalBallProjection m hm δ u hu)
    (fun C=>actualPhysicalBallProjection m hm δ B hB C-actualPhysicalBallProjection m hm δ A hA C)
  have h2:=homogeneousSqMass_sub m (actualPhysicalBallProjection m hm δ B hB) (actualPhysicalBallProjection m hm δ A hA)
  apply h1.trans
  have huE:homogeneousSqMass m (actualPhysicalBallProjection m hm δ u hu)≤complexExchangeEnergy (m+1) g:=
    (actualPhysicalBallMassContraction m hm δ u hu).trans (unmaskedPinDifference_neighbor m _ _ hab g)
  have hAE:=actualMaskedLowParentPinTrace m hm δ hδ hδ1 a b (neighbor_ne _ _ hab) g hg hcard
  have hBE:=actualMaskedLowParentPinTrace m hm δ hδ hδ1 b a (neighbor_ne _ _ ((neighbor_symm _ _).mp hab)) g hg hcard
  apply le_trans (mul_le_mul_left' (add_le_add huE (h2.trans (mul_le_mul_left' (add_le_add hBE hAE) _))) _)
  ring_nf
  exact le_refl (_:ℝ≥0∞)

theorem actualLowChildPinDifference (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1)
    (a b:Site) (hab:neighbor a b) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy (m+2) g≠⊤):
    let u:=actualPhysicalBallProjection (m+2) (by omega) δ g hg
    homogeneousSqMass (m+1) (pinDifference a b u)≤
      2*(volume (actualMomentumBall δ)*complexExchangeEnergy (m+2) g)+8*
        (((m+1:ℕ):ℝ≥0∞)*((m+2:ℕ):ℝ≥0∞)*ENNReal.ofReal (15*δ*Real.log (2+((m+2:ℕ):ℝ)/δ))*
          ((36000*((m+2:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+2) g)):=by
  intro u
  rw [pinDifference_decomposition_sub]
  have h1:=homogeneousSqMass_sub (m+1) (unmaskedPinDifference a b u) (fun C=>maskedPinSlice b a u C-maskedPinSlice a b u C)
  have h2:=homogeneousSqMass_sub (m+1) (maskedPinSlice b a u) (maskedPinSlice a b u)
  apply h1.trans
  have huE:=unmaskedPinDifference_lowChild (m+1) δ a b hab g hg
  have hAE:homogeneousSqMass (m+1) (maskedPinSlice a b u)≤_ :=
    (maskedPinSlice_mass (m+1) a b u).trans (actualLowTwoPinAnchoredTrace m δ hδ hδ1 a b (neighbor_ne _ _ hab) g hg hE)
  have hBE:homogeneousSqMass (m+1) (maskedPinSlice b a u)≤_ :=
    (maskedPinSlice_mass (m+1) b a u).trans (actualLowTwoPinAnchoredTrace m δ hδ hδ1 b a (neighbor_ne _ _ ((neighbor_symm _ _).mp hab)) g hg hE)
  apply le_trans (mul_le_mul_left' (add_le_add huE (h2.trans (mul_le_mul_left' (add_le_add hBE hAE) _))) _)
  ring_nf
  exact le_refl (_:ℝ≥0∞)

#print axioms actualLowParentPinDifference
#print axioms actualLowChildPinDifference
end
end ASEPTwoPin
