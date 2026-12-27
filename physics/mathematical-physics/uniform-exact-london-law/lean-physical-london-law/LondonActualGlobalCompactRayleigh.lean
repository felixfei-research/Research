import LondonActualGlobalCompactWeakCore
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable (μ:Measure LondonSpace)[IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S][Nonempty S]
abbrev LondonRawSpinWave := (S→LondonSpace)→(S→Fin 2)→ℂ
def londonPhysicalCompactPred (A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ)(g:LondonRawSpinWave (S:=S)):Prop:=
    (∀σ,ContDiff ℝ 1 (fun q=>g q σ)∧HasCompactSupport (fun q=>g q σ))∧
    (∀i j:S,i≠j→∀q σ,g (fun k=>q (Equiv.swap i j k)) (fun k=>σ (Equiv.swap i j k))= -g q σ)∧
    (∀q σ,londonSpinMatrixAction A (g q) σ=c*g q σ)

lemma londonPhysicalCompactPred_scale (A:(S→Fin 2)→(S→Fin 2)→ℂ)(c a:ℂ)
    (g:LondonRawSpinWave (S:=S))(h:londonPhysicalCompactPred A c g):
    londonPhysicalCompactPred A c (fun q σ=>a*g q σ):=by
  unfold londonPhysicalCompactPred at h ⊢
  refine ⟨fun σ=>⟨(h.1 σ).1.const_smul a,?_⟩,?_,?_⟩
  · exact (h.1 σ).2.comp_left (g:=fun z:ℂ=>a*z) (mul_zero a)
  · intro i j hij q σ
    change a*g (fun k=>q (Equiv.swap i j k)) (fun k=>σ (Equiv.swap i j k))= -(a*g q σ)
    rw [h.2.1 i j hij q σ,mul_neg]
  · intro q σ
    have H:londonSpinMatrixAction A (fun t=>a*g q t) σ=a*londonSpinMatrixAction A (g q) σ:=by
      unfold londonSpinMatrixAction
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _;ring
    rw [H,h.2.2 q σ]
    ring

lemma london_spinful_mass_scale (a:ℂ)(g:LondonRawSpinWave (S:=S)):
    londonSpinfulMass μ (fun q σ=>a*g q σ)=‖a‖^2*londonSpinfulMass μ g:=by
  unfold londonSpinfulMass
  simp only [norm_mul,mul_pow]
  simp_rw [integral_const_mul]
  rw [Finset.mul_sum]

lemma london_spinful_literal_energy_scale (hDim:Module.finrank ℝ LondonSpace=3)
    (b:Fin 3→LondonSpace)(y:S→LondonSpace)(a:ℂ)(g:LondonRawSpinWave (S:=S))
    (hg:∀σ,ContDiff ℝ 1 (fun q=>g q σ))(hc:∀σ,HasCompactSupport (fun q=>g q σ)):
    londonSpinfulLiteralEnergy μ b (londonLiteralCoulombPotential y) (fun q σ=>a*g q σ)=
      ‖a‖^2*londonSpinfulLiteralEnergy μ b (londonLiteralCoulombPotential y) g:=by
  have hG:∀σ,ContDiff ℝ 1 (fun q=>a*g q σ):=fun σ=>(hg σ).const_smul a
  have hC:∀σ,HasCompactSupport (fun q=>a*g q σ):=fun σ=>(hc σ).comp_left (g:=fun z:ℂ=>a*z) (mul_zero a)
  rw [london_compact_literal_energy_split μ hDim b y _ hG hC,london_compact_literal_energy_split μ hDim b y g hg hc]
  have hD(σ:S→Fin 2)(q:S→LondonSpace)(i:S)(j:Fin 3):
      fderiv ℝ (fun x=>a*g x σ) q (Pi.single i (b j))=a*fderiv ℝ (fun x=>g x σ) q (Pi.single i (b j)):=by
    exact congrArg (fun A:(S→LondonSpace)→L[ℝ]ℂ=>A (Pi.single i (b j)))
      (((hg σ).differentiable le_rfl q).hasFDerivAt.const_smul a).fderiv
  simp_rw [hD,norm_mul,mul_pow]
  have H(σ:S→Fin 2)(q:S→LondonSpace):
      londonLiteralCoulombPotential y q*(‖a‖^2*‖g q σ‖^2)=
        ‖a‖^2*(londonLiteralCoulombPotential y q*‖g q σ‖^2):=by ring
  simp_rw [H,integral_const_mul,←Finset.mul_sum]
  ring

def londonCompactRayleighValues (b:Fin 3→LondonSpace)(y:S→LondonSpace)
    (A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ):Set ℝ:=
  {r|∃g:LondonRawSpinWave (S:=S),londonPhysicalCompactPred A c g∧0<londonSpinfulMass μ g∧
      r=londonSpinfulLiteralEnergy μ b (londonLiteralCoulombPotential y) g/londonSpinfulMass μ g}

/-- Every compact Rayleigh quotient is actually attained by a
normalized weak form vector in the same literal spin sector. -/
theorem londonCompactRayleighValues_subset_weak (hDim:Module.finrank ℝ LondonSpace=3)
    (b:Fin 3→LondonSpace)(y:S→LondonSpace)(A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ):
    londonCompactRayleighValues μ b y A c ⊆
    londonWeakSpinfulEnergy μ b y '' londonPhysicalWeakSpinSector μ b A c:=by
  rintro r ⟨g,hg,hm,rfl⟩
  let a:ℂ:=(Real.sqrt (londonSpinfulMass μ g))⁻¹
  let h:LondonRawSpinWave (S:=S):=fun q σ=>a*g q σ
  have hPred:londonPhysicalCompactPred A c h:=londonPhysicalCompactPred_scale A c a g hg
  have hNorm:‖a‖^2=(londonSpinfulMass μ g)⁻¹:=by
    unfold a
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,Real.sq_sqrt hm.le]
  let U:=londonCompactWeakData μ b h (fun σ=>(hPred.1 σ).1) (fun σ=>(hPred.1 σ).2)
  refine ⟨U,?_,?_⟩
  · change londonWeakFermionic μ h ∧ londonWeakSpinEigen μ A c h ∧ londonSpinfulMass μ h=1
    refine ⟨?_,?_,?_⟩
    · intro i j hij σ
      exact Eventually.of_forall (fun q=>hPred.2.1 i j hij q σ)
    · intro σ
      exact Eventually.of_forall (fun q=>hPred.2.2 q σ)
    · unfold h
      rw [london_spinful_mass_scale μ,hNorm,inv_mul_cancel₀ hm.ne']
  · unfold U
    rw [londonCompactWeakData_energy μ hDim]
    unfold h
    rw [london_spinful_literal_energy_scale μ hDim b y a g (fun σ=>(hg.1 σ).1) (fun σ=>(hg.1 σ).2),hNorm]
    ring

/-- The compact physical core has exactly the same sharp variational
lower bounds as the complete weak H¹ spin form. This identifies the
Rayleigh infimum needed for the Friedrichs realization without
replacing the original physical weak-energy definition. -/
theorem londonCompactRayleighValues_lowerBounds (hDim:Module.finrank ℝ LondonSpace=3)
    (b:OrthonormalBasis (Fin 3) ℝ LondonSpace)(y:S→LondonSpace)
    (A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ):
    lowerBounds (londonCompactRayleighValues μ b y A c)=
    lowerBounds (londonWeakSpinfulEnergy μ b y '' londonPhysicalWeakSpinSector μ b A c):=by
  apply Set.Subset.antisymm
  · intro m hm r hr
    obtain ⟨U,hU,rfl⟩:=hr
    change londonWeakFermionic μ U.wave ∧ londonWeakSpinEigen μ A c U.wave ∧ londonSpinfulMass μ U.wave=1 at hU
    obtain ⟨g,hg,hA,hE,_,hMass,hEnergy⟩:=
      actual_london_closed_spin_energy_approx μ hDim b y U A c hU.1 hU.2.1
    rw [hU.2.2] at hMass
    have hPos:∀ᶠn in atTop,0<londonSpinfulMass μ (g n):=
      hMass.eventually (lt_mem_nhds zero_lt_one)
    have hquot:=hEnergy.div hMass one_ne_zero
    have hBound:∀ᶠn in atTop,m≤
        londonSpinfulLiteralEnergy μ b (londonLiteralCoulombPotential y) (g n)/londonSpinfulMass μ (g n):=
      hPos.mono (fun n hn=>hm ⟨g n,⟨hg n,hA n,hE n⟩,hn,rfl⟩)
    simpa only [div_one] using ge_of_tendsto hquot hBound
  · intro m hm r hr
    exact hm (londonCompactRayleighValues_subset_weak μ hDim b y A c hr)

theorem londonCompactRayleighValues_infimum (hDim:Module.finrank ℝ LondonSpace=3)
    (b:OrthonormalBasis (Fin 3) ℝ LondonSpace)(y:S→LondonSpace)(A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ)
    (hN:(londonPhysicalWeakSpinSector μ b A c).Nonempty)
    (hB:BddBelow (londonWeakSpinfulEnergy μ b y '' londonPhysicalWeakSpinSector μ b A c)):
    sInf (londonCompactRayleighValues μ b y A c)=londonPhysicalWeakSpinInfimum μ b y A c:=by
  have hEq:=londonCompactRayleighValues_lowerBounds μ hDim b y A c
  have hB':BddBelow (londonCompactRayleighValues μ b y A c):=by
    change (lowerBounds (londonCompactRayleighValues μ b y A c)).Nonempty
    rw [hEq];exact hB
  have hN':(londonCompactRayleighValues μ b y A c).Nonempty:=by
    obtain ⟨U,hU⟩:=hN
    change londonWeakFermionic μ U.wave ∧ londonWeakSpinEigen μ A c U.wave ∧ londonSpinfulMass μ U.wave=1 at hU
    obtain ⟨g,hg,hA,hE,_,hMass,_⟩:=actual_london_closed_spin_energy_approx μ hDim b y U A c hU.1 hU.2.1
    rw [hU.2.2] at hMass
    obtain ⟨n,hn⟩:=(hMass.eventually (lt_mem_nhds zero_lt_one)).exists
    exact ⟨_,g n,⟨hg n,hA n,hE n⟩,hn,rfl⟩
  have hNw:(londonWeakSpinfulEnergy μ b y '' londonPhysicalWeakSpinSector μ b A c).Nonempty:=hN.image _
  unfold londonPhysicalWeakSpinInfimum
  have hG:=isGLB_csInf hNw hB
  change IsGreatest (lowerBounds _) _ at hG
  rw [←hEq] at hG
  exact (isGLB_csInf hN' hB').unique hG

#print axioms londonCompactRayleighValues_subset_weak
#print axioms londonCompactRayleighValues_lowerBounds
#print axioms londonCompactRayleighValues_infimum
end
end LondonLower
