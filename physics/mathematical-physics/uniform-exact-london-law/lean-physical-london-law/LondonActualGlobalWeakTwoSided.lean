import LondonActualGlobalCanonicalUpperClosedWitness
import LondonActualGlobalTotalSpin
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 13000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
universe u
variable (μ:Measure LondonSpace)[IsAddHaarMeasure μ]
variable {S:Type u}[Fintype S][DecidableEq S]

def londonPhysicalWeakSpinSector (b:Fin 3→LondonSpace)(A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ):
    Set (LondonPhysicalWeakSpinData (S:=S) μ b):=
  {U | londonWeakFermionic μ U.wave ∧ londonWeakSpinEigen μ A c U.wave ∧ londonSpinfulMass μ U.wave=1}

def londonPhysicalWeakSpinInfimum (b:Fin 3→LondonSpace)(y:S→LondonSpace)
    (A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ):ℝ:=
  sInf (londonWeakSpinfulEnergy μ b y '' londonPhysicalWeakSpinSector μ b A c)

/-- All nonempty physical spin eigenspaces in the actual H¹ domain
come from a nonzero finite spin eigenvector; a normalized one is
available. This is not a hypothesis about attainable electronic
spatial states. -/
theorem actual_london_nonempty_weak_spin_sector_tensor
    (b:Fin 3→LondonSpace)(A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ)
    (hN:(londonPhysicalWeakSpinSector μ b A c).Nonempty):
    ∃ζ:(S→Fin 2)→ℂ,(∑t:S→Fin 2,‖ζ t‖^2)=1 ∧
      (∀s,londonSpinMatrixAction A ζ s=c*ζ s):=by
  obtain ⟨U,hU⟩:=hN
  change londonWeakFermionic μ U.wave ∧ londonWeakSpinEigen μ A c U.wave ∧ londonSpinfulMass μ U.wave=1 at hU
  let ν:=londonManyMeasure μ S
  have hE:∀ᵐq:S→LondonSpace ∂ν,∀σ:S→Fin 2,londonSpinMatrixAction A (U.wave q) σ=c*U.wave q σ:=by
    rw [ae_all_iff];exact hU.2.1
  have hNot:¬(∀ᵐq:S→LondonSpace ∂ν,∀σ:S→Fin 2,U.wave q σ=0):=by
    intro H
    have Hσ(σ:S→Fin 2):(∫q,‖U.wave q σ‖^2 ∂ν)=0:=by
      have HE:(fun q=>‖U.wave q σ‖^2)=ᶠ[ae ν]fun _=>0:=H.mono (fun q hq=>by simp [hq σ])
      rw [integral_congr_ae HE,integral_zero]
    have H0:londonSpinfulMass μ U.wave=0:=by
      unfold londonSpinfulMass
      exact Finset.sum_eq_zero (fun σ _=>Hσ σ)
    linarith only [H0,hU.2.2]
  have hExists:∃q:S→LondonSpace,(∀σ:S→Fin 2,londonSpinMatrixAction A (U.wave q) σ=c*U.wave q σ) ∧
      (∃σ:S→Fin 2,U.wave q σ≠0):=by
    by_contra H
    push_neg at H
    apply hNot
    exact hE.mono (fun q hq σ=>H q hq σ)
  obtain ⟨q,hq,σ,hσ⟩:=hExists
  let M:=∑t:S→Fin 2,‖U.wave q t‖^2
  have hM:0<M:=(sq_pos_of_pos (norm_pos_iff.mpr hσ)).trans_le
    (Finset.single_le_sum (fun t _=>sq_nonneg ‖U.wave q t‖) (Finset.mem_univ σ))
  let k:ℝ:=(Real.sqrt M)⁻¹
  have hk:0<k:=by unfold k;positivity
  let ζ:=fun t=>(k:ℂ)*U.wave q t
  refine ⟨ζ,?_,?_⟩
  · unfold ζ
    simp_rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,←Finset.mul_sum]
    change k^2*M=1
    unfold k
    rw [inv_pow,Real.sq_sqrt hM.le,inv_mul_cancel₀ hM.ne']
  · intro s
    unfold ζ londonSpinMatrixAction
    calc
      _=(k:ℂ)*(∑t:S→Fin 2,A s t*U.wave q t):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl;intro t _;ring
      _=(k:ℂ)*(c*U.wave q s):=by rw [←londonSpinMatrixAction,hq s]
      _=_:=by ring

/-- Uniform actual Coulomb London law on the same full weak Sobolev
form domain for lower and upper. The actual finite spin matrix
eigenspace is arbitrary, provided it is nonempty in spin space.
The separation precedes the finite particle count, geometry, spin
matrix, spectral parameter and normalized spin eigenvector. -/
theorem actual_london_global_uniform_C6_weak_two_sided
    (hDim:Module.finrank ℝ LondonSpace=3)(hVolume:μ.real (ball (0:LondonSpace) 1)=4*Real.pi/3)
    (b:OrthonormalBasis (Fin 3) ℝ LondonSpace)(e:LondonSpace)(he:‖e‖=1)
    {τ:ℝ}(hτ:0<τ):
    let C6:=londonActualCanonicalC6 μ hDim b e he
    ∃R0:ℝ,1<R0 ∧ ∀(S:Type u)[Fintype S][LinearOrder S][Nonempty S],
      ∀(y:S→LondonSpace)(R:ℝ),R0≤R→(∀i:S,∃j:S,j≠i)→(∀i j:S,i≠j→R≤dist (y i) (y j))→
      ∀(A:(S→Fin 2)→(S→Fin 2)→ℂ),londonSpinPermutationInvariant A→∀c:ℂ,
      ∀ζ:(S→Fin 2)→ℂ,(∑t:S→Fin 2,‖ζ t‖^2)=1→(∀s,londonSpinMatrixAction A ζ s=c*ζ s)→
      let W6:=londonWeight (fun i j=>dist (y i) (y j))
      let E0:=londonPhysicalWeakSpinInfimum μ b y A c
      (londonPhysicalWeakSpinSector μ b A c).Nonempty ∧
      BddBelow (londonWeakSpinfulEnergy μ b y '' londonPhysicalWeakSpinSector μ b A c) ∧
      -(C6+τ)*W6≤E0+(Fintype.card S:ℝ)/2 ∧
      E0+(Fintype.card S:ℝ)/2≤-(C6-τ)*W6:=by
  intro C6
  obtain ⟨RL,hRL,HL⟩:=actual_london_global_uniform_C6_weak_lower μ hDim hVolume b e he hτ
  obtain ⟨RU,hRU,HU⟩:=actual_london_uniform_fermionic_upper_canonical_closed_witness μ hDim b e he hτ
  let R0:=max RL RU
  refine ⟨R0,hRL.trans_le (le_max_left _ _),?_⟩
  intro S _ _ _ y R hR hOther hSep A hA c ζ hζ hEigen W6 E0
  have hLower(U:LondonPhysicalWeakSpinData (S:=S) μ b)(hU:U∈londonPhysicalWeakSpinSector μ b A c):
      -(C6+τ)*W6-(Fintype.card S:ℝ)/2≤londonWeakSpinfulEnergy μ b y U:=by
    change londonWeakFermionic μ U.wave ∧ londonWeakSpinEigen μ A c U.wave ∧ londonSpinfulMass μ U.wave=1 at hU
    have H:=HL S y R ((le_max_left _ _).trans hR) hOther hSep U A c hU.1 hU.2.1
    dsimp only at H
    rw [hU.2.2,mul_one,mul_one] at H
    change -(C6+τ)*W6≤_ at H
    linarith only [H]
  obtain ⟨P,hM,hD,hEnergy⟩:=HU S y R ((le_max_right _ _).trans hR) hOther hSep ζ hζ
  obtain ⟨U,hWave,hAnti,hEN⟩:=hD
  have hSpin:londonWeakSpinEigen μ A c U.wave:=by
    intro s
    apply Eventually.of_forall
    intro q
    rw [hWave]
    exact london_spin_matrix_eigen_trial y P ζ A hA c hEigen q s
  have hMass:londonSpinfulMass μ U.wave=1:=by rw [hWave];exact hM
  have hU:U∈londonPhysicalWeakSpinSector μ b A c:=⟨hAnti,hSpin,hMass⟩
  let X:=londonWeakSpinfulEnergy μ b y '' londonPhysicalWeakSpinSector μ b A c
  have hX:X.Nonempty:=⟨londonWeakSpinfulEnergy μ b y U,⟨U,hU,rfl⟩⟩
  have hB:BddBelow X:=⟨-(C6+τ)*W6-(Fintype.card S:ℝ)/2,by
    rintro _ ⟨V,hV,rfl⟩;exact hLower V hV⟩
  have hLo:-(C6+τ)*W6-(Fintype.card S:ℝ)/2≤sInf X:=le_csInf hX (by
    rintro _ ⟨V,hV,rfl⟩;exact hLower V hV)
  have hUp:sInf X≤londonWeakSpinfulEnergy μ b y U:=csInf_le hB ⟨U,hU,rfl⟩
  rw [hEN] at hUp
  change londonFermionPhysicalForm μ b y P ζ+(Fintype.card S:ℝ)/2≤-(C6-τ)*W6 at hEnergy
  change -(C6+τ)*W6-(Fintype.card S:ℝ)/2≤E0 at hLo
  change E0≤londonFermionPhysicalForm μ b y P ζ at hUp
  exact ⟨⟨U,hU⟩,hB,by linarith only [hLo],by linarith only [hUp,hEnergy]⟩

#print axioms actual_london_nonempty_weak_spin_sector_tensor
#print axioms actual_london_global_uniform_C6_weak_two_sided
end
end LondonLower
