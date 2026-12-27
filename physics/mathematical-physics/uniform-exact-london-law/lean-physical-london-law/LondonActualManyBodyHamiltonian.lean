import LondonActualSpinPhysicalEmbedding
import LondonActualSelfAdjointRealShift
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open LondonOperator
open scoped BigOperators ENNReal Topology InnerProductSpace LinearPMap
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {S:Type*}[Fintype S][DecidableEq S][Nonempty S]
variable {A:(S→Fin 2)→(S→Fin 2)→ℂ}{c:ℂ}
variable {μ:Measure LondonSpace}[IsAddHaarMeasure μ]
variable {hDim:finrank ℝ LondonSpace=3}{b:OrthonormalBasis (Fin 3) ℝ LondonSpace}{y:S→LondonSpace}

def londonActualShiftedManyBodyHamiltonian:
    londonSpinL2Sector μ A c→ₗ.[ℂ] londonSpinL2Sector μ A c:=
  formOperator (londonSpinPhysicalEmbedding (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) (A:=A) (c:=c))
    londonSpinPhysicalEmbedding_dense

/-- The genuine physical finite-N antisymmetric spin-sector Coulomb
Hamiltonian, via the established completion of its literal compact
form and the canonical self-adjoint representation, with the explicit
positive construction shift subtracted. -/
def londonActualManyBodyHamiltonian:
    londonSpinL2Sector μ A c→ₗ.[ℂ] londonSpinL2Sector μ A c:=
  londonShiftedOperator
    (londonActualShiftedManyBodyHamiltonian (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) (A:=A) (c:=c))
    (londonGlobalFormShift S)

theorem actual_london_manybody_hamiltonian_selfadjoint:
    IsSelfAdjoint (londonActualManyBodyHamiltonian (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) (A:=A) (c:=c)):=
  londonShiftedOperator_selfadjoint _ (formOperator_selfadjoint _ _) _

lemma londonSpinPhysicalEmbedding_core_mass (f:LondonSpinEnergyCarrier μ hDim b y A c):
    ‖londonSpinPhysicalEmbedding (londonSpinCompletionEmbed f)‖^2=londonSpinfulMass μ f.core.val:=by
  change ‖londonSpinWaveCLM (londonSpinCompletionEmbed f)‖^2=_
  rw [londonSpinL2_norm_sq]
  simp_rw [londonSpinWaveCLM_read,londonSpinEnergyMass_core,londonCompactSpinMass_norm]
  rfl

lemma londonSpinCompletion_core_energy (f:LondonSpinEnergyCarrier μ hDim b y A c):
    ‖londonSpinCompletionEmbed f‖^2=
    londonSpinfulLiteralEnergy μ b (londonLiteralCoulombPotential y) f.core.val+
      londonGlobalFormShift S*londonSpinfulMass μ f.core.val:=by
  rw [LinearIsometry.norm_map,londonSpinEnergyCarrier_norm,londonSpinCoreForm_diag]

/-- Exact graph of the unshifted Hamiltonian: the completed literal
Coulomb form agrees against every completed test vector, after
subtracting the explicit mass term. -/
theorem actual_london_manybody_hamiltonian_graph
    (x z:londonSpinL2Sector μ A c):
    (x,z)∈(londonActualManyBodyHamiltonian (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) (A:=A) (c:=c)).graph ↔
    ∃u:LondonSpinEnergyHilbert μ hDim b y A c,londonSpinPhysicalEmbedding u=x∧∀v,
      ⟪u,v⟫_ℂ- (londonGlobalFormShift S:ℂ)*⟪x,londonSpinPhysicalEmbedding v⟫_ℂ=
        ⟪z,londonSpinPhysicalEmbedding v⟫_ℂ:=by
  unfold londonActualManyBodyHamiltonian londonActualShiftedManyBodyHamiltonian
  rw [londonShiftedOperator_graph,formOperator_graph_iff]
  constructor
  · rintro ⟨u,hu,H⟩
    refine ⟨u,hu,fun v=>?_⟩
    rw [H,inner_add_left,inner_smul_left,Complex.conj_ofReal,add_sub_cancel_right]
  · rintro ⟨u,hu,H⟩
    refine ⟨u,hu,fun v=>?_⟩
    rw [inner_add_left,inner_smul_left,Complex.conj_ofReal]
    exact sub_eq_iff_eq_add.mp (H v)

lemma londonSpinFormValues_lowerBounds (r:ℝ):
    r∈lowerBounds (physicalFormValues (londonSpinPhysicalEmbedding (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) (A:=A) (c:=c)))↔
    r-londonGlobalFormShift S∈lowerBounds (londonCompactRayleighValues μ b y A c):=by
  let J:LondonSpinEnergyHilbert μ hDim b y A c→L[ℂ] londonSpinL2Sector μ A c:=londonSpinPhysicalEmbedding
  let e:LondonSpinEnergyCarrier μ hDim b y A c→ₗᵢ[ℂ] LondonSpinEnergyHilbert μ hDim b y A c:=londonSpinCompletionEmbed
  let k:=londonGlobalFormShift S
  change r∈lowerBounds (physicalFormValues J)↔r-k∈lowerBounds (londonCompactRayleighValues μ b y A c)
  constructor
  · intro hr z hz
    obtain ⟨g,hg,hgM,rfl⟩:=hz
    let f:LondonSpinEnergyCarrier μ hDim b y A c:=⟨⟨g,hg⟩⟩
    have H:=formLower_unnormalized J r hr (e f)
    unfold J e at H
    rw [londonSpinPhysicalEmbedding_core_mass,londonSpinCompletion_core_energy] at H
    change r*londonSpinfulMass μ g≤londonSpinfulLiteralEnergy μ b (londonLiteralCoulombPotential y) g+k*londonSpinfulMass μ g at H
    apply (le_div_iff₀ hgM).2
    nlinarith only [H]
  · intro hr
    have hC:IsClosed {u:LondonSpinEnergyHilbert μ hDim b y A c|r*‖J u‖^2≤‖u‖^2}:=
      isClosed_le (continuous_const.mul (J.continuous.norm.pow 2)) (continuous_norm.pow 2)
    have hD:DenseRange e:=Completion.denseRange_coe
    have hAll(u:LondonSpinEnergyHilbert μ hDim b y A c):r*‖J u‖^2≤‖u‖^2:=by
      refine hD.induction_on u hC (fun f=>?_)
      change r*‖J (e f)‖^2≤‖e f‖^2
      by_cases hz:‖J (e f)‖=0
      · rw [hz,zero_pow (by norm_num:2≠0),mul_zero];exact sq_nonneg _
      · have hM:0<londonSpinfulMass μ f.core.val:=by
          rw [←londonSpinPhysicalEmbedding_core_mass f]
          exact sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
        have H:=hr (show londonSpinfulLiteralEnergy μ b (londonLiteralCoulombPotential y) f.core.val/londonSpinfulMass μ f.core.val∈
            londonCompactRayleighValues μ b y A c from ⟨f.core.val,f.core.property,hM,rfl⟩)
        have HH:=(le_div_iff₀ hM).1 H
        unfold J e
        rw [londonSpinPhysicalEmbedding_core_mass,londonSpinCompletion_core_energy]
        nlinarith only [HH]
    rintro z ⟨u,hu,rfl⟩
    have H:=hAll u
    rwa [hu,one_pow,mul_one] at H

theorem actual_london_manybody_spectral_bottom
    (hN:(londonPhysicalWeakSpinSector μ b A c).Nonempty)
    (hB:BddBelow (londonWeakSpinfulEnergy μ b y '' londonPhysicalWeakSpinSector μ b A c)):
    IsGLB (londonRealSpectrum (londonActualManyBodyHamiltonian (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) (A:=A) (c:=c)))
      (londonPhysicalWeakSpinInfimum μ b y A c):=by
  let J:LondonSpinEnergyHilbert μ hDim b y A c→L[ℂ] londonSpinL2Sector μ A c:=londonSpinPhysicalEmbedding
  let e:LondonSpinEnergyCarrier μ hDim b y A c→ₗᵢ[ℂ] LondonSpinEnergyHilbert μ hDim b y A c:=londonSpinCompletionEmbed
  let k:=londonGlobalFormShift S
  let m:=londonPhysicalWeakSpinInfimum μ b y A c
  have hGC:IsGLB (londonCompactRayleighValues μ b y A c) m:=by
    have H:=isGLB_csInf (hN.image (londonWeakSpinfulEnergy μ b y)) hB
    change IsGreatest (lowerBounds (londonWeakSpinfulEnergy μ b y '' londonPhysicalWeakSpinSector μ b A c)) m at H
    rw [←londonCompactRayleighValues_lowerBounds μ hDim b y A c] at H
    exact H
  have hGF:IsGLB (physicalFormValues J) (m+k):=by
    constructor
    · apply (londonSpinFormValues_lowerBounds (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) (A:=A) (c:=c) (m+k)).2
      change m+k-k∈lowerBounds (londonCompactRayleighValues μ b y A c)
      simpa only [add_sub_cancel_right] using hGC.1
    · intro z hz
      have H:=hGC.2 ((londonSpinFormValues_lowerBounds (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) (A:=A) (c:=c) z).1 hz)
      linarith only [H]
  have hNE:(physicalFormValues J).Nonempty:=by
    obtain ⟨U,hU⟩:=hN
    change londonWeakFermionic μ U.wave∧londonWeakSpinEigen μ A c U.wave∧londonSpinfulMass μ U.wave=1 at hU
    obtain ⟨g,hg,hA,hE,_,hMass,_⟩:=actual_london_closed_spin_energy_approx μ hDim b y U A c hU.1 hU.2.1
    rw [hU.2.2] at hMass
    obtain ⟨n,hn⟩:=(hMass.eventually (lt_mem_nhds zero_lt_one)).exists
    let f:LondonSpinEnergyCarrier μ hDim b y A c:=⟨⟨g n,⟨hg n,hA n,hE n⟩⟩⟩
    have hMass':0<‖J (e f)‖^2:=by unfold J e;rw [londonSpinPhysicalEmbedding_core_mass];exact hn
    have hPositive:0<‖J (e f)‖:=by nlinarith only [hMass',norm_nonneg (J (e f))]
    let v:LondonSpinEnergyHilbert μ hDim b y A c:=(↑(‖J (e f)‖⁻¹):ℂ)•e f
    refine ⟨‖v‖^2,⟨v,?_,rfl⟩⟩
    unfold v
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hPositive),inv_mul_cancel₀ hPositive.ne']
  have hSF:=formOperator_spectral_bottom J londonSpinPhysicalEmbedding_dense londonSpinPhysicalEmbedding_injective hNE
  have hEq:sInf (physicalFormValues J)=m+k:=(isGLB_csInf hNE (physicalFormValues_bddBelow J)).unique hGF
  rw [hEq] at hSF
  have H:=londonShiftedOperator_spectral_bottom _ k (m+k) hSF
  simpa only [add_sub_cancel_right] using H

#print axioms actual_london_manybody_hamiltonian_selfadjoint
#print axioms actual_london_manybody_hamiltonian_graph
#print axioms actual_london_manybody_spectral_bottom
end
end LondonLower
