import LuRowlettActualRescaledSignedDual
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Pointwise
namespace LuRowlettLogPotential
noncomputable section

theorem rescaledCoordinateRegular (X:ℂ→ℝ) (r s:ℝ)
    (hX:ContinuousOn X (r • closedAnnulus))
    (hXd:∀ z∈r • closedAnnulus,DifferentiableAt ℝ X z)
    (hXc:ContinuousOn (fderiv ℝ X) (r • closedAnnulus)):
    ContinuousOn (rescaledCoordinate X r s) closedAnnulus ∧
    (∀ w∈closedAnnulus,DifferentiableAt ℝ (rescaledCoordinate X r s) w) ∧
    ContinuousOn (fderiv ℝ (rescaledCoordinate X r s)) closedAnnulus:=by
  have hmap:MapsTo (fun w:ℂ=>r • w) closedAnnulus (r • closedAnnulus):=fun w hw=>smul_mem_smul_set hw
  have hc:Continuous (fun w:ℂ=>r • w):=continuous_const.smul continuous_id
  refine ⟨continuousOn_const.mul (hX.comp hc.continuousOn hmap),?_,?_⟩
  · intro w hw
    have h1:DifferentiableAt ℝ (fun w:ℂ=>r • w) w:=by fun_prop
    exact (differentiableAt_const _).mul ((hXd _ (hmap hw)).comp w h1)
  · apply ((hXc.comp hc.continuousOn hmap).const_smul (s⁻¹*r)).congr
    intro w hw
    exact rescaledCoordinateFDeriv X r s w (hXd _ (hmap hw))

theorem rescaledNormalRegular (N:ℂ→ℝ) (r:ℝ)
    (hN:ContinuousOn N (r • closedAnnulus))
    (hNd:∀ z∈r • closedAnnulus,DifferentiableAt ℝ N z)
    (hNc:ContinuousOn (fderiv ℝ N) (r • closedAnnulus)):
    ContinuousOn (fun w=>N (r • w)) closedAnnulus ∧
    (∀ w∈closedAnnulus,DifferentiableAt ℝ (fun z=>N (r • z)) w) ∧
    ContinuousOn (fderiv ℝ (fun w=>N (r • w))) closedAnnulus:=by
  have he:rescaledCoordinate N r 1=(fun w=>N (r • w)):=by funext w; unfold rescaledCoordinate;rw [inv_one,one_mul]
  exact he ▸ rescaledCoordinateRegular N r 1 hN hNd hNc

#print axioms rescaledCoordinateRegular
#print axioms rescaledNormalRegular
end
end LuRowlettLogPotential
