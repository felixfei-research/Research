import LondonActualDirichletCoordinateMultiplier
import LondonActualNeutralDefectAbsorption
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J S A:Type*}[Fintype J][DecidableEq J][Fintype S][DecidableEq S][Fintype A][DecidableEq A]
variable {K:Type*}[Fintype K]

/-- With fixed positions of defect sources, the actual neutral wave's
marginal multiplications are bounded by a common charge-field budget
and measured neutral excitation. All neutral coordinates may be
entangled; the ground mass, excitation and energy are actual product
Haar integrals, rather than supplied Hilbert marginals. -/
theorem actual_london_neutral_fixed_defect_field (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis K ℝ E)
    (ζ:E→ℝ)(Φ:J→E→ℝ)(grad:E→E)
    (hζ:Continuous ζ)(hζint:Integrable ζ μ)(hζsq:Integrable (fun x=>(ζ x)^2) μ)
    (hSupp:∀z,1≤‖z‖→ζ z=0)(hMassζ:(∫x,ζ x ∂μ)=1)(hPos:∀x,0≤ζ x)
    (hΦ:∀j,Continuous (Φ j))(Bsrc:J→ℝ)(hBsrc:∀j,0≤Bsrc j)(hBound:∀j x,|Φ j x|≤Bsrc j)
    (hgrad:Continuous grad)(hGradL2:MemLp grad 2 μ)
    (hDeriv:∀x,HasFDerivAt (fun u=>∑j,Φ j u) (innerSL ℝ (grad x)) x)
    {B C:ℝ}(hB:0≤B)(hC:0≤C)(hTotalBound:∀x,‖∑j,Φ j x‖≤B)(hGBound:∀x,‖grad x‖≤C)
    (external:Finset J)(z:J→E)(y:S→E)(s ell:S→ℝ)(hs:∀i,0<s i)
    (hsep:∀i j,i≠j→s i≤dist (y i) (y j))
    {L M D β AExt:ℝ}(hL:0<L)(hM:0<M)(hβ:0<β)(hAExt:0≤AExt)
    (hEll:∀i,L≤ell i)(hsmall:∀i,M*ell i+ell i+M*L≤s i/100)
    (hExtBound:∀j∈external,Bsrc j≤AExt)
    (hCoulomb:(∫x,‖grad x‖^2 ∂μ)=8*Real.pi*D)
    (u:S→LondonAtomicH1Graph μ)(hu:∀i,u i∈londonAtomicDirichlet μ (ell i))(hMu:∀i,‖(u i).1‖=1)
    (hRemote:∀i j,j∉external∨z j∉ball (y i) (M*ell i+ell i+M*L)→
      londonCellGroundScalar μ ζ (Φ j) (M*ell i) (ell i) (y i) ((u i).1:E→ℝ)=0)
    (p:S→A)(F:(A→E)→ℝ)(hFM:Measurable F)(hF:MemLp F 2 (Measure.pi (fun _:A=>μ)))
    (hFS:∀q i,ell i≤‖q (p i)‖→F q=0):
    let ν:=Measure.pi (fun _:A=>μ)
    let mass:=∫q:A→E,(F q)^2 ∂ν
    let P:=fun i=>londonCoordinateGroundProj μ ((u i).1:E→ℝ) F (p i)
    let W:=fun i=>londonPhysicalDefectPotential μ ζ (fun x=>∑j,Φ j x) (M*ell i) (y i)
    (∀i:S,Integrable (fun q:A→E=>W i (q (p i))*(F q)^2) ν) ∧
    -β*(∑i:S,(mass-(∫q:A→E,(P i q)^2 ∂ν)))-
      (2*AExt*(external.card:ℝ)+9/(4*β)*(8*Real.pi*(∫x,(ζ x)^2 ∂μ)/(M^3*L))*D)*mass≤
    ∑i:S,∫q:A→E,W i (q (p i))*(F q)^2 ∂ν:=by
  intro ν mass P W
  let Φtot:=fun x=>∑j,Φ j x
  let g:=fun i:S=>((u i).1:E→ℝ)
  let d:=fun i=>londonCellGroundScalar μ ζ Φtot (M*ell i) (ell i) (y i) (g i)
  have hΦtot:Continuous Φtot:=continuous_finset_sum _ (fun j _=>hΦ j)
  have hT(i:S):0<M*ell i:=mul_pos hM (hL.trans_le (hEll i))
  have hsmall':∀i,M*ell i+ell i≤s i/100:=fun i=>by linarith only [hsmall i,mul_pos hM hL]
  obtain ⟨t,ht,hW,hBudget⟩:=actual_london_physical_defect_potential_budget μ hDim b ζ Φtot grad
    hζ hζint hζsq hSupp hΦtot hgrad hGradL2 hDeriv hB hC hTotalBound hGBound y s ell hs hsep
      hL hM hEll hsmall' hCoulomb
  have hg(i:S):MemLp (g i) 2 (μ.restrict (ball (0:E) (ell i))):=(Lp.memLp (u i).1).restrict _
  have hNorm(i:S):(∫x in ball (0:E) (ell i),(g i x)^2 ∂μ)=1:=by
    rw [←integral_indicator measurableSet_ball]
    have hEq:(∫x:E,(ball (0:E) (ell i)).indicator (fun x=>(g i x)^2) x ∂μ)=(∫x:E,(g i x)^2 ∂μ):=by
      apply integral_congr_ae
      filter_upwards [actual_london_dirichlet_zero_exterior μ (ell i) (u i) (hu i)] with x hx
      by_cases h:x∈ball (0:E) (ell i)
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h,show g i x=0 from hx (by simpa [mem_ball,dist_eq_norm,not_lt] using h)]
        simp
    rw [hEq]
    simp only [pow_two,g]
    rw [london_l2_mass_pairing μ,real_inner_self_eq_norm_sq,hMu i,one_pow]
  have hd:=actual_london_ground_exterior_ledger μ hDim ζ Φ hζ hζint hMassζ hPos hΦ Bsrc hBsrc hBound
    external z hAExt hExtBound y s ell (fun i=>M*ell i) (fun i=>M*ell i+ell i+M*L) hs hsep
    hsmall hT g hg hNorm hRemote
  change (∑i,|d i|)≤2*AExt*(external.card:ℝ) at hd
  have H(i:S):=actual_london_dirichlet_coordinate_multiplier_young μ (W i)
    (actual_london_physical_potential_measurable μ ζ Φtot hζ hΦtot (M*ell i) (y i))
    (mul_nonneg (hL.trans_le (hEll i)).le (ht i)) hβ (hW i) (u i) (hu i) (hMu i) F hFM hF (p i)
    (fun q h=>hFS q i h)
  refine ⟨fun i=>(H i).1,?_⟩
  have hOne(i:S): -β*(mass-(∫q:A→E,(P i q)^2 ∂ν))-(|d i|+9*(ell i*t i)^2/(4*β))*mass≤
      ∫q:A→E,W i (q (p i))*(F q)^2 ∂ν:=(H i).2
  have Hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hOne i)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,Finset.sum_add_distrib] at Hsum
  have hFactor:(∑i:S,9*(ell i*t i)^2/(4*β))=9/(4*β)*(∑i:S,(ell i)^2*(t i)^2):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _;ring
  rw [hFactor] at Hsum
  have HB:=mul_le_mul_of_nonneg_left hBudget (show 0≤9/(4*β) by positivity)
  have hMass:0≤mass:=integral_nonneg (fun x=>sq_nonneg _)
  have HH:=mul_le_mul_of_nonneg_right (add_le_add hd HB) hMass
  linarith only [Hsum,HH]

#print axioms actual_london_neutral_fixed_defect_field
end
end LondonLower
