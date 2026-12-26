import LondonActualPointSourceCoulombForms
import LondonActualNeutralPointComparisonWeighted
import LondonActualFiniteCrossIntegral
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J S T:Type*}[Fintype J][DecidableEq J][Fintype S][DecidableEq S][Fintype T][DecidableEq T]

/-- Integrated unsmoothed physical neutral--defect Coulomb inequality.
Each defect source is a fixed nucleus or one translated spectator
coordinate. Absolute Coulomb-form integrability and almost-everywhere
electron noncollision follow from the actual compact-coordinate
theorem. Only the genuine support geometry of the assignment is
required. -/
theorem actual_london_integrated_point_neutral_defect (hDim:Module.finrank ℝ E=3)
    (p:LondonRadialNormalizedBlob μ)(external:Finset J)
    (z:J→(T→E)→E)(hz:∀j,Measurable (z j))
    (hSource:∀j,(∃v:E,z j=fun _=>v)∨(∃k:T,∃a:E,z j=fun v=>a+v k))
    (r w:J→ℝ)(hr:∀j,0<r j)
    (y:S→E)(s ell:S→ℝ){L M:ℝ}(hL:0<L)(hM:0<M)(hs:∀i,0<s i)
    (hEll:∀i,0<ell i)(hSep:∀i k,i≠k→s i≤dist (y i) (y k))
    (hSmall:∀i,M*ell i+M*L≤s i/100)
    (hExt:∀j∈external,r j=M*L ∧ w j= -1)
    (F:((S⊕T)→E)→ℝ)(hF:Continuous F)(hFS:HasCompactSupport F)
    (hLoc:∀q i,ell i≤‖q (Sum.inl i)‖→F q=0)
    (hRemote:∀v:T→E,(∀x:S→E,londonNeutralSpectatorSlice F v x=0)∨
      (∀i j,j∉external → r j+M*ell i+ell i≤dist (y i) (z j v)))
    (hOut:∀v:T→E,(∀x:S→E,londonNeutralSpectatorSlice F v x=0)∨
      (∀i j,j∈external→L/2≤dist (y i) (z j v)))
    (hWI:let sp:=londonNeutralSpectatorSplit (E:=E) S T
      let Φ:=fun v:T→E=>londonChargePotential μ (londonSignedDensity p.ζ w (fun j=>z j v) r Finset.univ)
      ∀i:S,Integrable (fun q:(S⊕T)→E=>londonPhysicalDefectPotential μ p.ζ (Φ (sp q).2) (M*ell i) (y i) (q (Sum.inl i))*(F q)^2) (londonManyMeasure μ (S⊕T))):
    let ν:=londonManyMeasure μ (S⊕T)
    let sp:=londonNeutralSpectatorSplit (E:=E) S T
    let mass:=∫q:(S⊕T)→E,(F q)^2 ∂ν
    let Φ:=fun v:T→E=>londonChargePotential μ (londonSignedDensity p.ζ w (fun j=>z j v) r Finset.univ)
    let W:=fun i q=>londonPhysicalDefectPotential μ p.ζ (Φ (sp q).2) (M*ell i) (y i) (q (Sum.inl i))
    let V:=fun i j q=>w j*(londonCoulombKernel (y i) (z j (sp q).2)-
      londonCoulombKernel (y i+q (Sum.inl i)) (z j (sp q).2))
    (∀i:S,Integrable (fun q:(S⊕T)→E=>W i q*(F q)^2) ν) ∧
    (∀i:S,∀j:J,Integrable (fun q:(S⊕T)→E=>V i j q*(F q)^2) ν) ∧
    (∑i:S,∫q:(S⊕T)→E,W i q*(F q)^2 ∂ν)-(2/L)*(external.card:ℝ)*mass≤
      ∑i:S,∑j:J,∫q:(S⊕T)→E,V i j q*(F q)^2 ∂ν:=by
  intro ν sp mass Φ W V
  have hFL:MemLp F 2 ν:=hF.memLp_of_hasCompactSupport hFS
  have hWI'(i:S):Integrable (fun q=>W i q*(F q)^2) ν:=hWI i
  let KP:=fun i j q=>londonCoulombKernel (y i) (z j (sp q).2)
  let KE:=fun i j q=>londonCoulombKernel (y i+q (Sum.inl i)) (z j (sp q).2)
  have hC(i:S)(j:J):
      Integrable (fun q=>KP i j q*(F q)^2) ν ∧ Integrable (fun q=>KE i j q*(F q)^2) ν ∧
      (∀ᵐq:(S⊕T)→E ∂ν,y i+q (Sum.inl i)≠z j (sp q).2):=
    actual_london_point_source_coulomb_forms μ hDim F hF hFS i (y i) (z j) (hSource j)
  have hVI(i:S)(j:J):Integrable (fun q=>V i j q*(F q)^2) ν:=by
    have hE:(fun q:(S⊕T)→E=>V i j q*(F q)^2)=
        fun q=>w j*(KP i j q*(F q)^2-KE i j q*(F q)^2):=by
      funext q;unfold V KP KE;ring
    rw [hE]
    exact ((hC i j).1.sub (hC i j).2.1).const_mul (w j)
  refine ⟨hWI',hVI,?_⟩
  have hAE:∀ᵐq:(S⊕T)→E ∂ν,∀i:S,∀j:J,y i+q (Sum.inl i)≠z j (sp q).2:=by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact fun j=>(hC i j).2.2
  have hPoint:∀ᵐq:(S⊕T)→E ∂ν,
      (∑i:S,W i q*(F q)^2)-(2/L)*(external.card:ℝ)*(F q)^2≤∑i:S,∑j:J,V i j q*(F q)^2:=by
    filter_upwards [hAE] with q hq
    exact actual_london_neutral_point_comparison_weighted μ hDim p external z r w hr y s ell
      hL hM hs hEll hSep hSmall hExt F hLoc hRemote hOut q hq
  exact actual_london_finite_cross_integral ν (fun i q=>W i q*(F q)^2)
    (fun i j q=>V i j q*(F q)^2) (fun q=>(F q)^2) ((2/L)*(external.card:ℝ)) hWI' hVI hFL.integrable_sq hPoint
#print axioms actual_london_integrated_point_neutral_defect
end
end LondonLower
