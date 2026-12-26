import LondonActualGlobalWeakTwoSided
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
universe u
variable (μ:Measure LondonSpace)[IsAddHaarMeasure μ]
variable {S:Type u}[Fintype S][DecidableEq S]

/-- The ordinary physical total-spin eigenspace, with the finite
spin-one-half total angular momentum square acting on the spin
tensor at almost every spatial configuration. -/
def londonPhysicalTotalSpinSector (b:Fin 3→LondonSpace)(s:ℝ):
    Set (LondonPhysicalWeakSpinData (S:=S) μ b):=
  londonPhysicalWeakSpinSector μ b londonTotalSpinSquare ((s*(s+1):ℝ):ℂ)

def londonPhysicalTotalSpinInfimum (b:Fin 3→LondonSpace)(y:S→LondonSpace)(s:ℝ):ℝ:=
  londonPhysicalWeakSpinInfimum μ b y londonTotalSpinSquare ((s*(s+1):ℝ):ℂ)

/-- True relative remainder on the entire physical weak form domain.
The statement covers every allowed total-spin sector, namely every
spin-one-half tensor sector with the specified nonzero eigenspace.
It supplies a physical normalized trial and proves the infimum is
finite, rather than presupposing either. The threshold is uniform in
particle count, configuration, and spin sector. -/
theorem actual_london_global_uniform_total_spin_London_law
    (hDim:Module.finrank ℝ LondonSpace=3)(hVolume:μ.real (ball (0:LondonSpace) 1)=4*Real.pi/3)
    (b:OrthonormalBasis (Fin 3) ℝ LondonSpace)(e:LondonSpace)(he:‖e‖=1)
    {τ:ℝ}(hτ:0<τ):
    let C6:=londonActualCanonicalC6 μ hDim b e he
    ∃R0:ℝ,1<R0 ∧ ∀(S:Type u)[Fintype S][LinearOrder S][Nonempty S],
      ∀(y:S→LondonSpace)(R:ℝ),R0≤R→(∀i:S,∃j:S,j≠i)→(∀i j:S,i≠j→R≤dist (y i) (y j))→
      ∀s:ℝ,
      ((∃ζ:(S→Fin 2)→ℂ,(∑t:S→Fin 2,‖ζ t‖^2)=1 ∧
        (∀t,londonSpinMatrixAction londonTotalSpinSquare ζ t=((s*(s+1):ℝ):ℂ)*ζ t))↔
        (londonPhysicalTotalSpinSector (S:=S) μ b s).Nonempty) ∧
      ((londonPhysicalTotalSpinSector (S:=S) μ b s).Nonempty→
        let W6:=londonWeight (fun i j=>dist (y i) (y j))
        let E0:=londonPhysicalTotalSpinInfimum μ b y s
        BddBelow (londonWeakSpinfulEnergy μ b y '' londonPhysicalTotalSpinSector μ b s) ∧
        |E0+(Fintype.card S:ℝ)/2+C6*W6|≤τ*W6):=by
  intro C6
  obtain ⟨R0,hR0,H⟩:=actual_london_global_uniform_C6_weak_two_sided μ hDim hVolume b e he hτ
  refine ⟨R0,hR0,?_⟩
  intro S _ _ _ y R hR hOther hSep s
  let A:=londonTotalSpinSquare (S:=S)
  let c:ℂ:=((s*(s+1):ℝ):ℂ)
  have hInv:londonSpinPermutationInvariant A:=actual_london_total_spin_square_permutation
  have hAll(ζ:(S→Fin 2)→ℂ)(hζ:(∑t:S→Fin 2,‖ζ t‖^2)=1)
      (hE:∀t,londonSpinMatrixAction A ζ t=c*ζ t):=
    H S y R hR hOther hSep A hInv c ζ hζ hE
  constructor
  · constructor
    · rintro ⟨ζ,hζ,hE⟩
      exact (hAll ζ hζ hE).1
    · intro hN
      exact actual_london_nonempty_weak_spin_sector_tensor μ b A c hN
  · intro hN W6 E0
    obtain ⟨ζ,hζ,hE⟩:=actual_london_nonempty_weak_spin_sector_tensor μ b A c hN
    obtain ⟨_,hB,hLo,hUp⟩:=hAll ζ hζ hE
    change -(C6+τ)*W6≤E0+(Fintype.card S:ℝ)/2 at hLo
    change E0+(Fintype.card S:ℝ)/2≤-(C6-τ)*W6 at hUp
    refine ⟨hB,abs_le.mpr ⟨?_,?_⟩⟩
    · linarith only [hLo]
    · linarith only [hUp]

/-- In particular, the ordinary unrestricted fermionic form (the
zero spin matrix) obeys the identical uniform relative remainder. -/
theorem actual_london_global_uniform_unrestricted_London_law
    (hDim:Module.finrank ℝ LondonSpace=3)(hVolume:μ.real (ball (0:LondonSpace) 1)=4*Real.pi/3)
    (b:OrthonormalBasis (Fin 3) ℝ LondonSpace)(e:LondonSpace)(he:‖e‖=1)
    {τ:ℝ}(hτ:0<τ):
    let C6:=londonActualCanonicalC6 μ hDim b e he
    ∃R0:ℝ,1<R0 ∧ ∀(S:Type u)[Fintype S][LinearOrder S][Nonempty S],
      ∀(y:S→LondonSpace)(R:ℝ),R0≤R→(∀i:S,∃j:S,j≠i)→(∀i j:S,i≠j→R≤dist (y i) (y j))→
      let A:(S→Fin 2)→(S→Fin 2)→ℂ:=fun _ _=>0
      let W6:=londonWeight (fun i j=>dist (y i) (y j))
      let E0:=londonPhysicalWeakSpinInfimum μ b y A 0
      (londonPhysicalWeakSpinSector μ b A 0).Nonempty ∧
      BddBelow (londonWeakSpinfulEnergy μ b y '' londonPhysicalWeakSpinSector μ b A 0) ∧
      |E0+(Fintype.card S:ℝ)/2+C6*W6|≤τ*W6:=by
  intro C6
  obtain ⟨R0,hR0,H⟩:=actual_london_global_uniform_C6_weak_two_sided μ hDim hVolume b e he hτ
  refine ⟨R0,hR0,?_⟩
  intro S _ _ _ y R hR hOther hSep A W6 E0
  let t0:S→Fin 2:=fun _=>0
  let w:(S→Fin 2)→ℂ:=fun t=>if t=t0 then 1 else 0
  have hw:(∑t:S→Fin 2,‖w t‖^2)=1:=by
    unfold w
    rw [Fintype.sum_eq_single t0]
    · simp
    · intro t ht;simp [ht]
  have hA:londonSpinPermutationInvariant A:=by intro π s t;rfl
  have hE(t:S→Fin 2):londonSpinMatrixAction A w t=0*w t:=by unfold londonSpinMatrixAction A;simp
  obtain ⟨hN,hB,hLo,hUp⟩:=H S y R hR hOther hSep A hA 0 w hw hE
  change -(C6+τ)*W6≤E0+(Fintype.card S:ℝ)/2 at hLo
  change E0+(Fintype.card S:ℝ)/2≤-(C6-τ)*W6 at hUp
  refine ⟨hN,hB,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [hLo]
  · linarith only [hUp]

#print axioms actual_london_global_uniform_total_spin_London_law
#print axioms actual_london_global_uniform_unrestricted_London_law
end
end LondonLower
