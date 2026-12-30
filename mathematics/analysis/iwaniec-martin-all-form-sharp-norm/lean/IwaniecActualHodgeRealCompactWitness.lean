import IwaniecActualRealFourierWitness
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Complex Real Topology
open scoped FourierTransform BigOperators ENNReal
namespace IwaniecMartin
variable (m:ℕ) (p:ℝ) [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal p)]
local notation "J" => Fin (m+2)
local notation "Z" => ActualComplexExteriorSpace J
local notation "U" => EuclideanSpace ℝ J
local notation "L" => Lp Z (ENNReal.ofReal p) (volume : Measure U)

theorem actual_Hodge_Lp_real_compact_degree_lower_witness (hp:2<p) (r:ℕ) (hr:r≤m) (C:ℝ) (hC:C<p-1) :
    ∃ f g:U→Z, ∃ hf:MemLp f (ENNReal.ofReal p) volume,∃ hg:MemLp g (ENNReal.ofReal p) volume,
      Continuous f ∧ Continuous g ∧ HasCompactSupport f ∧ HasCompactSupport g ∧
      Integrable f ∧ Integrable g ∧ MemLp f 2 volume ∧ MemLp g 2 volume ∧
      (∀ x,actualComplexExteriorImag (f x)=0) ∧ (∀ x,actualComplexExteriorImag (g x)=0) ∧
      (∀ x,ActualComplexExteriorDegree (r+1) (f x)) ∧ (∀ x,ActualComplexExteriorDegree (r+1) (g x)) ∧
      actualHodgeLpUpper p hp (hf.toLp f)=hg.toLp g ∧ 0<‖hf.toLp f‖ ∧ C*‖hf.toLp f‖<‖hg.toLp g‖ := by
  obtain ⟨f,g,hf,hg,hfk,hgk,hf2,hg2,hfd,hgd,hfr,hgr,hF,hNZ,hRat⟩ :=
    actual_all_degree_real_Lp_Fourier_lower_witness m r hr p C hp hC
  let E:=EuclideanSpace.measurableEquiv J
  have hE:=EuclideanSpace.volume_preserving_measurableEquiv J
  let F (x:U):Z:=f x.ofLp
  let G (x:U):Z:=g x.ofLp
  have hFc:Continuous F:=f.continuous.comp (EuclideanSpace.equiv J ℝ).continuous
  have hGc:Continuous G:=g.continuous.comp (EuclideanSpace.equiv J ℝ).continuous
  have hFK:HasCompactSupport F:=hfk.comp_homeomorph (EuclideanSpace.equiv J ℝ).toHomeomorph
  have hGK:HasCompactSupport G:=hgk.comp_homeomorph (EuclideanSpace.equiv J ℝ).toHomeomorph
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
  refine ⟨F,G,hFp,hGp,hFc,hGc,hFK,hGK,hFI,hGI,hF2,hG2,fun x=>hfr x.ofLp,fun x=>hgr x.ofLp,fun x=>hfd x.ofLp,fun x=>hgd x.ofLp,
    actual_Hodge_Lp_fourier_pair p hp F G hFI hGI hF2 hG2 hFp hGp hFG,?_ ,?_⟩
  · rwa [hNF]
  · rwa [hNF,hNG]


#print axioms IwaniecMartin.actual_Hodge_Lp_real_compact_degree_lower_witness
end IwaniecMartin
