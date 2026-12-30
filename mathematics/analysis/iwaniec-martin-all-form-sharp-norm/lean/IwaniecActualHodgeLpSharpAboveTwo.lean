import IwaniecActualHodgeFourierWitnessAgreement
import IwaniecActualDenseOperatorExtension
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory Filter Set Complex Real Topology
open scoped FourierTransform BigOperators ENNReal
namespace IwaniecMartin
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I

theorem actual_coordinate_Lp_norm_transfer (f:(I→ℝ)→W) (p:ℝ≥0∞)
    (hf:MemLp f p volume) :
    ‖(hf.comp_measurePreserving (EuclideanSpace.volume_preserving_measurableEquiv I)).toLp (fun x:V=>f x.ofLp)‖=‖hf.toLp f‖ := by
  rw [Lp.norm_toLp,Lp.norm_toLp]
  congr 1
  exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (EuclideanSpace.volume_preserving_measurableEquiv I)

variable (m:ℕ) (p:ℝ) [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal p)]
local notation "J" => Fin (m+2)
local notation "Z" => ActualComplexExteriorSpace J
local notation "U" => EuclideanSpace ℝ J
local notation "L" => Lp Z (ENNReal.ofReal p) (volume : Measure U)

theorem actual_Hodge_Lp_degree_lower_witness (hp:2<p) (r:ℕ) (hr:r≤m) (C:ℝ) (hC:C<p-1) :
    ∃ f g:U→Z, ∃ hf:MemLp f (ENNReal.ofReal p) volume,∃ hg:MemLp g (ENNReal.ofReal p) volume,
      Integrable f ∧ Integrable g ∧ MemLp f 2 volume ∧ MemLp g 2 volume ∧
      (∀ x,ActualComplexExteriorDegree (r+1) (f x)) ∧ (∀ x,ActualComplexExteriorDegree (r+1) (g x)) ∧
      actualHodgeLpUpper p hp (hf.toLp f)=hg.toLp g ∧ 0<‖hf.toLp f‖ ∧ C*‖hf.toLp f‖<‖hg.toLp g‖ := by
  obtain ⟨f,g,hf,hg,hfk,hgk,hf2,hg2,hfd,hgd,hF,hNZ,hRat⟩ :=
    actual_all_degree_Lp_Fourier_lower_witness m r hr p C hp hC
  let E:=EuclideanSpace.measurableEquiv J
  have hE:=EuclideanSpace.volume_preserving_measurableEquiv J
  let F (x:U):Z:=f x.ofLp
  let G (x:U):Z:=g x.ofLp
  have hFI:Integrable F:=hE.integrable_comp_of_integrable (f.continuous.integrable_of_hasCompactSupport hfk)
  have hGI:Integrable G:=hE.integrable_comp_of_integrable (g.continuous.integrable_of_hasCompactSupport hgk)
  have hFp:MemLp F (ENNReal.ofReal p) volume:=hf.comp_measurePreserving hE
  have hGp:MemLp G (ENNReal.ofReal p) volume:=hg.comp_measurePreserving hE
  have hF2:MemLp F 2 volume:=hf2.comp_measurePreserving hE
  have hG2:MemLp G 2 volume:=hg2.comp_measurePreserving hE
  have hFG (ξ:U):𝓕 G ξ=actualHodgeFrequency ξ (𝓕 F ξ) := by
    have h1:𝓕 F ξ=actualCoordinateFourier f ξ.ofLp:=actual_coordinate_Fourier_eq f ξ.ofLp
    have h2:𝓕 G ξ=actualCoordinateFourier g ξ.ofLp:=actual_coordinate_Fourier_eq g ξ.ofLp
    rw [h1,h2,actualHodgeFrequency,hF]
  have hNF:‖hFp.toLp F‖=‖hf.toLp f‖:=actual_coordinate_Lp_norm_transfer f _ hf
  have hNG:‖hGp.toLp G‖=‖hg.toLp g‖:=actual_coordinate_Lp_norm_transfer g _ hg
  refine ⟨F,G,hFp,hGp,hFI,hGI,hF2,hG2,fun x=>hfd x.ofLp,fun x=>hgd x.ofLp,
    actual_Hodge_Lp_fourier_pair p hp F G hFI hGI hF2 hG2 hFp hGp hFG,?_ ,?_⟩
  · rwa [hNF]
  · rwa [hNF,hNG]

theorem actual_Hodge_Lp_sharp_above_two (hp:2<p) : ‖(actualHodgeLpUpper (n:=m+1) p hp : L→L[ℂ]L)‖=p-1 := by
  apply le_antisymm (actual_Hodge_Lp_upper p hp)
  by_contra h
  obtain ⟨f,g,hf,hg,_,_,_,_,_,_,hT,hn,hR⟩:=
    actual_Hodge_Lp_degree_lower_witness m p hp 0 (Nat.zero_le m) ‖actualHodgeLpUpper (n:=m+1) p hp‖ (lt_of_not_ge h)
  exact (not_lt_of_ge ((actualHodgeLpUpper p hp).le_opNorm (hf.toLp f))) (hT ▸ hR)

#print axioms IwaniecMartin.actual_coordinate_Lp_norm_transfer
#print axioms IwaniecMartin.actual_Hodge_Lp_degree_lower_witness
#print axioms IwaniecMartin.actual_Hodge_Lp_sharp_above_two
end IwaniecMartin
