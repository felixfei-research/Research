import ASEPFiniteRangeBulkPhysicalDirectionBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeBulkSwapPositiveDirectionPhysicalEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (z:Site) (hz:z∈S) (hzp:0<p z):
    asepFiniteRangeBulkSwapDirectionMass (actualPalmCylinderLp V g hG) z≤
      ENNReal.ofReal (4/p z)*ENNReal.ofReal (-2*(inner ℂ (actualPalmCylinderLp V g hG) (asepFiniteRangeCylinderGeneratorLp ρ S p V g hG)).re):=by
  let f:=actualPalmCylinderLp V g hG
  let M:=asepFiniteRangeCylinderBulkArrowMass ρ V g hG
  have H:=asepFiniteRangeBulkPhysicalDirectionBound ρ hρ hρ1 S hS p hp V g hG z hz
  have hE:asepFiniteRangeBulkSwapDirectionMass f z≤ENNReal.ofReal 4*∑'x,ENNReal.ofReal (M z x):=by
    unfold asepFiniteRangeBulkSwapDirectionMass
    rw [←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro x
    unfold asepFiniteRangeBulkSwapMassTerm
    split_ifs with h
    · rw [←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
      apply ENNReal.ofReal_le_ofReal
      have H0:=asepFiniteRangePhysicalSwapEnergyBound ρ hρ hρ1 V g hG z (hS z hz) x h.1 h.2
      change asepFiniteRangePhysicalSwapNorm f x (x+z)≤2*‖actualPalmCylinderLp _ _ (actualPalmBulkSiteOperatorSupport ρ V z x g hG)‖ at H0
      have H1:=pow_le_pow_left₀ (norm_nonneg _) H0 2
      unfold M asepFiniteRangeCylinderBulkArrowMass
      calc
        _≤_:=H1
        _=_:=by ring
    · exact zero_le _
  apply hE.trans
  have hmul:ENNReal.ofReal (4/p z)*ENNReal.ofReal (p z)=ENNReal.ofReal 4:=by
    rw [←ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ hzp.ne']
  rw [←hmul,mul_assoc]
  exact mul_le_mul_left' H _

theorem asepFiniteRangeBulkSwapSupportPhysicalEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z):
    ∃C:ℝ,0≤C∧∀(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0),
      asepFiniteRangeBulkSwapSupportMass (asepFiniteRangeSymPositiveSupport S p) (actualPalmCylinderLp V g hG)≤
        ENNReal.ofReal C*ENNReal.ofReal (-2*(inner ℂ (actualPalmCylinderLp V g hG) (asepFiniteRangeCylinderGeneratorLp ρ S p V g hG)).re):=by
  let T:=S.filter (fun z=>0<p z)
  let U:=T∪T.image (fun z=>-z)
  let c:=∑z∈T,4/p z
  have hc:0≤c:=Finset.sum_nonneg fun z hz=>div_nonneg (by norm_num) (hp z)
  refine ⟨(U.card:ℝ)*c,mul_nonneg (Nat.cast_nonneg _) hc,fun V g hG=>?_⟩
  let f:=actualPalmCylinderLp V g hG
  let E:=ENNReal.ofReal (-2*(inner ℂ f (asepFiniteRangeCylinderGeneratorLp ρ S p V g hG)).re)
  have hU(z:Site):z∈U↔z∈asepFiniteRangeSymPositiveSupport S p:=by
    unfold U T asepFiniteRangeSymPositiveSupport
    simp only [Finset.mem_union,Finset.mem_filter,Set.mem_setOf_eq,Finset.mem_image]
    constructor
    · rintro (h|⟨a,ha,e⟩)
      · exact Or.inl h
      · exact Or.inr (by rw [←e,neg_neg];exact ha)
    · rintro (h|h)
      · exact Or.inl h
      · exact Or.inr ⟨-z,h,neg_neg z⟩
  have hT(z:Site)(hz:z∈T):asepFiniteRangeBulkSwapDirectionMass f z≤ENNReal.ofReal c*E:=by
    have hh:=Finset.mem_filter.mp hz
    have H:=asepFiniteRangeBulkSwapPositiveDirectionPhysicalEnergy ρ hρ hρ1 S hS p hp V g hG z hh.1 hh.2
    have hcz:4/p z≤c:=Finset.single_le_sum (fun i _=>div_nonneg (by norm_num) (hp i)) hz
    exact H.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal hcz) E)
  have hU0(z:Site)(hz:z∈U):asepFiniteRangeBulkSwapDirectionMass f z≤ENNReal.ofReal c*E:=by
    rcases Finset.mem_union.mp hz with h|h
    · exact hT z h
    · obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp h
      rw [asepFiniteRangeBulkSwapDirectionMassSymm]
      exact hT a ha
  unfold asepFiniteRangeBulkSwapSupportMass
  rw [tsum_eq_sum (s:=U) (by intro z hz;rw [if_neg (fun h=>hz ((hU z).mpr h))])]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,mul_assoc]
  have H:=Finset.sum_le_sum (s:=U) (f:=fun z=>if z∈asepFiniteRangeSymPositiveSupport S p then asepFiniteRangeBulkSwapDirectionMass f z else 0)
      (g:=fun _=>ENNReal.ofReal c*E) (fun z hz=>by change (if z∈asepFiniteRangeSymPositiveSupport S p then asepFiniteRangeBulkSwapDirectionMass f z else 0)≤ENNReal.ofReal c*E;rw [if_pos ((hU z).mp hz)];exact hU0 z hz)
  change (∑z∈U,if z∈asepFiniteRangeSymPositiveSupport S p then asepFiniteRangeBulkSwapDirectionMass f z else 0)≤(U.card:ℝ≥0∞)*(ENNReal.ofReal c*E)
  simpa [Finset.sum_const,nsmul_eq_mul] using H

#print axioms asepFiniteRangeBulkSwapPositiveDirectionPhysicalEnergy
#print axioms asepFiniteRangeBulkSwapSupportPhysicalEnergy
end
end ASEPTwoPin
