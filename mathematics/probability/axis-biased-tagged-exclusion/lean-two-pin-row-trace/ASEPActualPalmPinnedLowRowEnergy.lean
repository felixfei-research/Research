import ASEPActualPalmVerticalAnchorConveyorSplit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualRowWeightedBond (n:ℕ) (f:Finset Site→ℂ) (a:Site×Site):ℝ≥0∞:=
  if rowBond a.1 a.2 then bondEnergy n f a.1 a.2 else 0

theorem actualRowEnergyBonds (n:ℕ) (f:Finset Site→ℂ):
    conveyorRowsEnergy n f=∑'a,actualRowWeightedBond n f a:=by
  unfold conveyorRowsEnergy
  rw [ENNReal.tsum_prod (f:=fun (a:Site×Site) (B:Finset Site)=>if rowBond a.1 a.2 ∧ B.card=n then ENNReal.ofReal (‖f B-f (swapSet a.1 a.2 B)‖^2) else 0)]
  apply tsum_congr;intro a
  unfold actualRowWeightedBond bondEnergy
  by_cases h:rowBond a.1 a.2 <;> simp [h,bondGrad]

def actualPinnedLowIncidentBound (m:ℕ) (δ:ℝ) (g:Finset Site→ℂ):ℝ≥0∞:=
    ((m+1:ℕ):ℝ≥0∞)*((m+2:ℕ):ℝ≥0∞)*ENNReal.ofReal (15*δ*Real.log (2+((m+2:ℕ):ℝ)/δ))*
      ((36000*((m+2:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+2) g)

theorem actualPinnedLowIncidentEnergy (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (heg:complexExchangeEnergy (m+2) g≠⊤)
    (z:Site) (a:Site×Site) (ha:neighbor a.1 a.2) (hz:a.1=z∨a.2=z):
    let G:=actualPhysicalBallProjection (m+2) (by omega) δ g hg
    weightedBond (m+1) (pinSlice z G) a≤2*actualPinnedLowIncidentBound m δ g:=by
  intro G
  unfold weightedBond
  rw [if_pos ha]
  rcases a with ⟨x,y⟩;rcases hz with hx|hy
  · change x=z at hx;subst x
    have hne:=neighbor_ne z y ha
    apply (incident_energy (m+1) G z y hne).trans
    exact mul_le_mul_left' (actualLowTwoPinAnchoredTrace m δ hδ hδ1 z y hne g hg heg) _
  · change y=z at hy;subst y
    rw [bondEnergy_symm]
    have hne:=neighbor_ne z x ((neighbor_symm x z).mp ha)
    apply (incident_energy (m+1) G z x hne).trans
    exact mul_le_mul_left' (actualLowTwoPinAnchoredTrace m δ hδ hδ1 z x hne g hg heg) _

theorem actualPinnedLowRowEnergy (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (heg:complexExchangeEnergy (m+2) g≠⊤)
    (z:Site):
    let G:=actualPhysicalBallProjection (m+2) (by omega) δ g hg
    conveyorRowsEnergy (m+1) (pinSlice z G)≤
      ENNReal.ofReal (2*(δ/Real.pi))*complexExchangeEnergy (m+2) g+16*actualPinnedLowIncidentBound m δ g:=by
  intro G
  let E:=actualPinnedLowIncidentBound m δ g
  rw [actualRowEnergyBonds]
  have hpt (a:Site×Site):actualRowWeightedBond (m+1) (pinSlice z G) a≤
      actualRowWeightedBond (m+2) G a+(if a∈incidentEdges z then 2*E else 0):=by
    by_cases ha:rowBond a.1 a.2
    · by_cases hz:a.1=z∨a.2=z
      · rw [if_pos (incidentEdges_mem z a ha.1 hz)]
        have H:=actualPinnedLowIncidentEnergy m δ hδ hδ1 g hg heg z a ha.1 hz
        unfold actualRowWeightedBond
        rw [if_pos ha,if_pos ha]
        unfold weightedBond at H
        dsimp only at H
        rw [if_pos ha.1] at H
        exact H.trans (le_add_self)
      · have hh:z≠a.1∧z≠a.2:=by tauto
        apply le_trans _ le_self_add
        simp [actualRowWeightedBond,ha,nonincident_energy (m+1) G a.1 a.2 z hh.1 hh.2]
    · simp [actualRowWeightedBond,ha]
  apply (ENNReal.tsum_le_tsum hpt).trans
  rw [ENNReal.tsum_add,←actualRowEnergyBonds,tsum_eq_sum (s:=incidentEdges z) (fun a ha=>by simp [ha])]
  have he:(∑ a∈incidentEdges z,if a∈incidentEdges z then 2*E else 0)=((incidentEdges z).card:ℝ≥0∞)*(2*E):=by
    rw [←nsmul_eq_mul,←Finset.sum_const]
    apply Finset.sum_congr rfl;intro a ha;simp [ha]
  rw [he]
  have hG:=actualPhysicalBallL2 (m+2) (by omega) δ g hg
  have hproj:actualCloudMomentumProjection (m+2) (by omega) δ G hG=G:=actualBallVerticalStripInclusion (m+2) (by omega) δ g hg
  have hrow:=actualProjectedConveyorRowEnergy (m+2) (by omega) δ hδ.le (lt_of_le_of_lt hδ1 (by nlinarith [Real.two_le_pi])) G hG
  rw [hproj] at hrow
  have H:=hrow.trans (mul_le_mul_left' (actualPhysicalBallEnergyContraction (m+2) (by omega) δ g hg) _)
  have hc:((incidentEdges z).card:ℝ≥0∞)≤8:=by exact_mod_cast incidentEdges_card z
  apply add_le_add H
  calc
    _≤8*(2*E):=mul_le_mul_right' hc _
    _=16*actualPinnedLowIncidentBound m δ g:=by unfold E;ring

#print axioms actualPinnedLowRowEnergy
end
end ASEPTwoPin
