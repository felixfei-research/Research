import LondonActualManyBodyHamiltonian
import LondonActualGlobalOperatorC6LondonLaw
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open LondonOperator
open scoped BigOperators ENNReal Topology InnerProductSpace LinearPMap
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
universe u
variable (μ:Measure LondonSpace)[IsAddHaarMeasure μ]
variable {S:Type u}[Fintype S][DecidableEq S][Nonempty S]

def londonPhysicalManyBodyEnergy (hDim:Module.finrank ℝ LondonSpace=3)(b:OrthonormalBasis (Fin 3) ℝ LondonSpace)
    (y:S→LondonSpace)(A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ):ℝ:=
  sInf (londonRealSpectrum (londonActualManyBodyHamiltonian (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) (A:=A) (c:=c)))

theorem londonPhysicalManyBodyEnergy_eq (hDim:Module.finrank ℝ LondonSpace=3)(b:OrthonormalBasis (Fin 3) ℝ LondonSpace)
    (y:S→LondonSpace)(A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ)
    (hN:(londonPhysicalWeakSpinSector μ b A c).Nonempty)
    (hB:BddBelow (londonWeakSpinfulEnergy μ b y '' londonPhysicalWeakSpinSector μ b A c)):
    londonPhysicalManyBodyEnergy μ hDim b y A c=londonPhysicalWeakSpinInfimum μ b y A c:=by
  let T:=londonRealSpectrum (londonActualManyBodyHamiltonian (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) (A:=A) (c:=c))
  let m:=londonPhysicalWeakSpinInfimum μ b y A c
  have hG:IsGLB T m:=actual_london_manybody_spectral_bottom hN hB
  have hNe:T.Nonempty:=by
    by_contra h
    have hz:m+1∈lowerBounds T:=by intro t ht;exact False.elim (h ⟨t,ht⟩)
    have H:=hG.2 hz
    linarith only [H]
  change sInf T=m
  exact (isGLB_csInf hNe ⟨m,hG.1⟩).unique hG

/-- Uniform two-sided London law in the conventional physical
self-adjoint many-body spectral-bottom formulation, with the actual
complex self-adjoint two-atom resolvent coefficient. For a nonempty
allowed spin sector the energy is the infimum of the real spectrum of
the explicitly constructed unshifted Coulomb Hamiltonian. -/
theorem actual_london_global_uniform_total_spin_spectral_London_law
    (hDim:Module.finrank ℝ LondonSpace=3)(hVolume:μ.real (ball (0:LondonSpace) 1)=4*Real.pi/3)
    (b:OrthonormalBasis (Fin 3) ℝ LondonSpace)(e:LondonSpace)(he:‖e‖=1)
    {τ:ℝ}(hτ:0<τ):
    let C6:=(⟪londonComplexPhysicalC6Source μ hDim e he,
      londonActualComplexOddInverse μ hDim b (londonComplexPhysicalC6Source μ hDim e he)⟫_ℂ).re
    ∃R0:ℝ,1<R0 ∧ ∀(S:Type u)[Fintype S][LinearOrder S][Nonempty S],
      ∀(y:S→LondonSpace)(R:ℝ),R0≤R→(∀i:S,∃j:S,j≠i)→(∀i j:S,i≠j→R≤dist (y i) (y j))→
      ∀s:ℝ,
      ((∃ζ:(S→Fin 2)→ℂ,(∑t:S→Fin 2,‖ζ t‖^2)=1 ∧
        (∀t,londonSpinMatrixAction londonTotalSpinSquare ζ t=((s*(s+1):ℝ):ℂ)*ζ t))↔
        (londonPhysicalTotalSpinSector (S:=S) μ b s).Nonempty) ∧
      ((londonPhysicalTotalSpinSector (S:=S) μ b s).Nonempty→
        let W6:=londonWeight (fun i j=>dist (y i) (y j))
        let E0:=londonPhysicalManyBodyEnergy μ hDim b y londonTotalSpinSquare ((s*(s+1):ℝ):ℂ)
        IsSelfAdjoint (londonActualManyBodyHamiltonian (μ:=μ) (hDim:=hDim) (b:=b) (y:=y)
          (A:=londonTotalSpinSquare) (c:=((s*(s+1):ℝ):ℂ))) ∧
        |E0+(Fintype.card S:ℝ)/2+C6*W6|≤τ*W6):=by
  intro C6
  obtain ⟨R0,hR0,H⟩:=actual_london_global_uniform_total_spin_complex_operator_C6_London_law μ hDim hVolume b e he hτ
  refine ⟨R0,hR0,?_⟩
  intro S _ _ _ y R hR hOther hSep s
  obtain ⟨hEquiv,hBound⟩:=H S y R hR hOther hSep s
  refine ⟨hEquiv,?_⟩
  intro hN W6 E0
  obtain ⟨hB,hEst⟩:=hBound hN
  have hEq:londonPhysicalManyBodyEnergy μ hDim b y londonTotalSpinSquare ((s*(s+1):ℝ):ℂ)=londonPhysicalTotalSpinInfimum μ b y s:=
    londonPhysicalManyBodyEnergy_eq μ hDim b y _ _ hN hB
  refine ⟨actual_london_manybody_hamiltonian_selfadjoint,?_⟩
  change |londonPhysicalManyBodyEnergy μ hDim b y londonTotalSpinSquare ((s*(s+1):ℝ):ℂ)+(Fintype.card S:ℝ)/2+C6*W6|≤τ*W6
  rw [hEq]
  exact hEst

theorem actual_london_global_uniform_unrestricted_spectral_London_law
    (hDim:Module.finrank ℝ LondonSpace=3)(hVolume:μ.real (ball (0:LondonSpace) 1)=4*Real.pi/3)
    (b:OrthonormalBasis (Fin 3) ℝ LondonSpace)(e:LondonSpace)(he:‖e‖=1)
    {τ:ℝ}(hτ:0<τ):
    let C6:=(⟪londonComplexPhysicalC6Source μ hDim e he,
      londonActualComplexOddInverse μ hDim b (londonComplexPhysicalC6Source μ hDim e he)⟫_ℂ).re
    ∃R0:ℝ,1<R0 ∧ ∀(S:Type u)[Fintype S][LinearOrder S][Nonempty S],
      ∀(y:S→LondonSpace)(R:ℝ),R0≤R→(∀i:S,∃j:S,j≠i)→(∀i j:S,i≠j→R≤dist (y i) (y j))→
      let A:(S→Fin 2)→(S→Fin 2)→ℂ:=fun _ _=>0
      let W6:=londonWeight (fun i j=>dist (y i) (y j))
      let E0:=londonPhysicalManyBodyEnergy μ hDim b y A 0
      (londonPhysicalWeakSpinSector μ b A 0).Nonempty ∧
      IsSelfAdjoint (londonActualManyBodyHamiltonian (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) (A:=A) (c:=0)) ∧
      |E0+(Fintype.card S:ℝ)/2+C6*W6|≤τ*W6:=by
  intro C6
  obtain ⟨R0,hR0,H⟩:=actual_london_global_uniform_unrestricted_complex_operator_C6_London_law μ hDim hVolume b e he hτ
  refine ⟨R0,hR0,?_⟩
  intro S _ _ _ y R hR hOther hSep A W6 E0
  obtain ⟨hN,hB,hEst⟩:=H S y R hR hOther hSep
  refine ⟨hN,actual_london_manybody_hamiltonian_selfadjoint,?_⟩
  change |londonPhysicalManyBodyEnergy μ hDim b y A 0+(Fintype.card S:ℝ)/2+C6*W6|≤τ*W6
  rw [londonPhysicalManyBodyEnergy_eq μ hDim b y A 0 hN hB]
  exact hEst

#print axioms actual_london_global_uniform_total_spin_spectral_London_law
#print axioms actual_london_global_uniform_unrestricted_spectral_London_law
end
end LondonLower
