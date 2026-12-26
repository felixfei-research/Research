import LondonActualGroundSourceLedger

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Metric Set Filter
open scoped BigOperators InnerProductSpace Topology
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J S K:Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S] [Fintype K]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def londonCellNeutralPotentialEnergy (ζ Φ:E→ℝ)(T ell:ℝ)(y:E)(ψ:E→H):ℝ:=
  ∫x in ball (0:E) ell,londonPhysicalDefectPotential μ ζ Φ T y x*‖ψ x‖^2 ∂μ

def londonCellExcitedMass (ell:ℝ)(g:E→ℝ)(ψ:E→H):ℝ:=
  londonMass (μ.restrict (ball (0:E) ell)) (londonExcitedPart (μ.restrict (ball (0:E) ell)) g ψ)

/-- Actual neutral coupling for all physical cells, with genuine
rank-one projected excitations and scalar ground source ledger.
Only per-remote-source classical harmonic averaging, actual smooth
Coulomb field realization and actual common marginal mass are supplied.
No aggregate neutral coupling or smoothing bound is assumed. -/
theorem actual_london_neutral_defect_relative
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis K ℝ E)
    (ζ:E→ℝ)(Φ:J→E→ℝ)(grad:E→E)
    (hζ:Continuous ζ)(hζint:Integrable ζ μ)(hζsq:Integrable (fun x=>(ζ x)^2) μ)
    (hSupp:∀z,1≤‖z‖→ζ z=0)(hMassζ:(∫x,ζ x ∂μ)=1)(hPos:∀x,0≤ζ x)
    (hΦ:∀j,Continuous (Φ j))(A:J→ℝ)(hA:∀j,0≤A j)(hBound:∀j x,|Φ j x|≤A j)
    (hgrad:Continuous grad)(hGradL2:MemLp grad 2 μ)
    (hDeriv:∀x,HasFDerivAt (fun u=>∑j,Φ j u) (innerSL ℝ (grad x)) x)
    {B C:ℝ}(hB:0≤B)(hC:0≤C)(hTotalBound:∀x,‖∑j,Φ j x‖≤B)(hGBound:∀x,‖grad x‖≤C)
    (external:Finset J)(z:J→E)(y:S→E)(s ell:S→ℝ)(hs:∀i,0<s i)
    (hsep:∀i j,i≠j→s i≤dist (y i) (y j))
    {L M D β AExt mass:ℝ}(hL:0<L)(hM:0<M)(hβ:0<β)(hAExt:0≤AExt)(hmass:0≤mass)
    (hEll:∀i,L≤ell i)(hsmall:∀i,M*ell i+ell i+M*L≤s i/100)
    (hExtBound:∀j∈external,A j≤AExt)
    (hCoulomb:(∫x,‖grad x‖^2 ∂μ)=8*Real.pi*D)
    (g:S→E→ℝ)(ψ:S→E→H)
    (hg:∀i,MemLp (g i) 2 (μ.restrict (ball (0:E) (ell i))))
    (hNorm:∀i,(∫x in ball (0:E) (ell i),(g i x)^2 ∂μ)=1)
    (hψ:∀i,MemLp (ψ i) 2 (μ.restrict (ball (0:E) (ell i))))
    (hMassψ:∀i,londonMass (μ.restrict (ball (0:E) (ell i))) (ψ i)=mass)
    (hRemote:∀i j,j∉external∨z j∉ball (y i) (M*ell i+ell i+M*L)→
      londonCellGroundScalar μ ζ (Φ j) (M*ell i) (ell i) (y i) (g i)=0):
    -(β*(∑i,(londonCellExcitedMass μ (ell i) (g i) (ψ i))^2))-
      (2*AExt*(external.card:ℝ)+9/(4*β)*(8*Real.pi*(∫x,(ζ x)^2 ∂μ)/(M^3*L))*D)*mass^2≤
    ∑i,londonCellNeutralPotentialEnergy μ ζ (fun u=>∑j,Φ j u) (M*ell i) (ell i) (y i) (ψ i) := by
  let Φtot:=fun u=>∑j,Φ j u
  let d:=fun i=>londonCellGroundScalar μ ζ Φtot (M*ell i) (ell i) (y i) (g i)
  let Q:=fun i=>londonCellExcitedMass μ (ell i) (g i) (ψ i)
  let V:=fun i=>londonCellNeutralPotentialEnergy μ ζ Φtot (M*ell i) (ell i) (y i) (ψ i)
  have hΦtot:Continuous Φtot:=continuous_finset_sum _ (fun j _=>hΦ j)
  have hT(i:S):0<M*ell i:=mul_pos hM (hL.trans_le (hEll i))
  have hsmall':∀i,M*ell i+ell i≤s i/100:=fun i=>by linarith only [hsmall i,mul_pos hM hL]
  obtain ⟨t,ht,hW,hBudget⟩:=actual_london_physical_defect_potential_budget μ hDim b ζ Φtot grad
    hζ hζint hζsq hSupp hΦtot hgrad hGradL2 hDeriv hB hC hTotalBound hGBound y s ell hs hsep
      hL hM hEll hsmall' hCoulomb
  have hd:=actual_london_ground_exterior_ledger μ hDim ζ Φ hζ hζint hMassζ hPos hΦ A hA hBound
    external z hAExt hExtBound y s ell (fun i=>M*ell i) (fun i=>M*ell i+ell i+M*L) hs hsep
    hsmall hT g hg hNorm hRemote
  change (∑i,|d i|)≤2*AExt*(external.card:ℝ) at hd
  have hLocal(i:S): -β*(Q i)^2-(|d i|+9*((ell i)*t i)^2/(4*β))*mass^2≤V i:=by
    let ν:=μ.restrict (ball (0:E) (ell i))
    let W:=londonPhysicalDefectPotential μ ζ Φtot (M*ell i) (y i)
    have hWM:AEStronglyMeasurable W ν:=(actual_london_physical_potential_measurable μ ζ Φtot hζ hΦtot (M*ell i) (y i)).aestronglyMeasurable
    have hBnd:∀ᵐx ∂ν,|W x|≤ell i*t i:=by
      filter_upwards [ae_restrict_mem (measurableSet_ball (x:=(0:E)) (ε:=ell i))] with x hx
      exact hW i x (by simpa [mem_ball,dist_eq_norm] using hx)
    have H:=actual_london_ground_projection_young ν W hWM
      (mul_nonneg (hL.trans_le (hEll i)).le (ht i)) hβ hBnd (g i) (hg i) (hNorm i) (ψ i) (hψ i)
    have H1:=H.2
    rw [hMassψ i] at H1
    exact H1
  have H:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hLocal i)
  have hFactor:(∑i,(-β*(Q i)^2-(|d i|+9*((ell i)*t i)^2/(4*β))*mass^2))=
      -(β*(∑i,(Q i)^2))-((∑i,|d i|)+9/(4*β)*(∑i,(ell i)^2*(t i)^2))*mass^2:=by
    rw [Finset.sum_sub_distrib]
    have HA:(∑i,-β*(Q i)^2)=-(β*(∑i,(Q i)^2)):=by
      rw [←Finset.mul_sum]
      ring
    have HB:(∑i,(|d i|+9*((ell i)*t i)^2/(4*β))*mass^2)=
      ((∑i,|d i|)+9/(4*β)*(∑i,(ell i)^2*(t i)^2))*mass^2:=by
      rw [←Finset.sum_mul,Finset.sum_add_distrib,Finset.mul_sum]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [HA,HB]
  rw [hFactor] at H
  have hB2:=mul_le_mul_of_nonneg_left hBudget (show 0≤9/(4*β) by positivity)
  have hB3:=mul_le_mul_of_nonneg_right (add_le_add hd hB2) (sq_nonneg mass)
  exact (show _≤_ by linarith only [hB3]).trans H

#print axioms actual_london_neutral_defect_relative
end
end LondonLower
