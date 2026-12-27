import FrohlichActualClusterEnergyBound
import FrohlichActualThermalRayleigh
/-! Translate the actual compact product arbitrarily far. This proves
subadditivity of the genuine spectral infimum under disjoint sum of
electron label sets; the positive mass product is exact. -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT LondonLower LondonOperator
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ][Nonempty ι][Nonempty κ]{q:ℕ}{α:ℝ}{hα:0≤α}

theorem finite_core_uniform_support {I:Type*}[Fintype I][DecidableEq I]
    (K:ℕ)(F:∀n,PhysicalSectorTest I q n):
    ∃R:ℝ,0≤R∧∀n<K,∀p∈Function.support (F n).value,‖p‖≤R:=by
  have H(n:ℕ):∃R:ℝ,0≤R∧∀p∈Function.support (F n).value,‖p‖≤R:=by
    obtain ⟨R,hR⟩:=(F n).compact.isCompact.isBounded.subset_closedBall 0
    refine ⟨max R 0,le_max_right _ _,?_⟩
    intro p hp
    have H:=hR (subset_tsupport _ hp)
    rw [mem_closedBall,dist_zero_right] at H
    exact H.trans (le_max_left _ _)
  choose R hR hB using H
  refine ⟨∑n∈Finset.range K,R n,Finset.sum_nonneg (fun n _=>hR n),?_⟩
  intro n hn p hp
  exact (hB n p hp).trans (Finset.single_le_sum (fun n _=>hR n) (Finset.mem_range.mpr hn))

theorem actual_core_rayleigh_bddBelow {I:Type*}[Fintype I][DecidableEq I][Nonempty I]:
    BddBelow (actualCompactFockRayleighValues I q α hα):=by
  obtain ⟨r,hr⟩:=physicalFormValues_bddBelow (actualFrohlichFormEmbedding (ι:=I) (q:=q) (α:=α) (hα:=hα))
  exact ⟨r-actualFrohlichShift I α,(actual_frohlich_core_rayleigh_lowerBounds r).mp hr⟩

theorem cluster_positive_distance_vector (R S d:ℝ)(hR:0≤R)(hS:0≤S)(hd:0<d):
    ∃z:PhysSpace,‖z‖-R-S=d:=by
  refine ⟨(R+S+d)•physBasis 0,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith:0≤R+S+d),physBasis.orthonormal.norm_eq_one,mul_one]
  ring

theorem cluster_error_tendsto_zero (A B:ℝ):
    Tendsto (fun d:ℝ=>A*d⁻¹+B*d^(-2:ℤ)) atTop (𝓝 0):=by
  have h:Tendsto (fun d:ℝ=>d⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have H:(fun d:ℝ=>A*d⁻¹+B*d^(-2:ℤ))=fun d=>A*d⁻¹+B*(d⁻¹)^2:=by
    funext d;rw [zpow_neg,inv_pow];rfl
  rw [H]
  simpa using (tendsto_const_nhds.mul h).add (tendsto_const_nhds.mul (h.pow 2))

def actualNeutralSpectralBottom (I:Type*)[Fintype I][DecidableEq I][Nonempty I](q:ℕ)(α:ℝ)(hα:0≤α):ℝ:=
  sInf (actualCompactFockRayleighValues I q α hα)

theorem actual_cluster_rayleigh_le (r s:ℝ)
    (hr:r∈actualCompactFockRayleighValues ι q α hα)(hs:s∈actualCompactFockRayleighValues κ q α hα):
    actualNeutralSpectralBottom (ι⊕κ) q α hα≤r+s:=by
  obtain ⟨K,F,hF,hr⟩:=hr
  obtain ⟨L,G,hG,hs⟩:=hs
  rw [actual_core_mass_exact] at hF hG hr hs
  let M:=actualCoreMass K F
  let N:=actualCoreMass L G
  let A:=α*(2*(Fintype.card ι:ℝ)*(Fintype.card κ:ℝ))*(M*N)
  let B:=Real.sqrt α*((Fintype.card κ:ℝ)*(Real.pi*Real.sqrt Real.pi)⁻¹*(actualFiniteFieldL1 K F*N)+
      (Fintype.card ι:ℝ)*(Real.pi*Real.sqrt Real.pi)⁻¹*(M*actualFiniteFieldL1 L G))
  obtain ⟨R,hR,hFR⟩:=finite_core_uniform_support K F
  obtain ⟨S,hS,hGS⟩:=finite_core_uniform_support L G
  have hM:0<M:=hF
  have hN:0<N:=hG
  have hMN:0<M*N:=mul_pos hM hN
  have er:(actualClosedCoreEnergy K F α hα)=r*M:=(eq_div_iff hM.ne').mp hr |>.symm
  have es:(actualClosedCoreEnergy L G α hα)=s*N:=(eq_div_iff hN.ne').mp hs |>.symm
  have hT:=cluster_error_tendsto_zero A B
  by_contra! HH
  let ε:=actualNeutralSpectralBottom (ι⊕κ) q α hα-(r+s)
  have he:0<ε:=sub_pos.mpr HH
  have hEvent:∀ᶠ d:ℝ in atTop,A*d⁻¹+B*d^(-2:ℤ)<ε*(M*N):=
    hT.eventually_lt_const (mul_pos he hMN)
  obtain ⟨d,hd,hD⟩:=Filter.Eventually.exists ((eventually_gt_atTop (0:ℝ)).and hEvent)
  obtain ⟨z,hz⟩:=cluster_positive_distance_vector R S d hR hS hd
  let H:=actualClusterFiniteFockTest K L F G z
  have H0:=actual_cluster_closed_core_bound K L F G z R S hFR hGS (hz.symm ▸ hd) α hα
  have hMass:physicalFockGraphMass (physicalFockTruncatedGraph (K+L) H)=M*N:=by
    rw [actual_core_mass_exact,H0.1]
  have hE:=H0.2
  change actualClosedCoreEnergy (K+L) H α hα≤_ at hE
  rw [er,es] at hE
  unfold clusterCrossConstant clusterRemoteFieldConstant at hE
  rw [hz] at hE
  change actualClosedCoreEnergy (K+L) H α hα≤
    r*M*N+M*(s*N)+α*(2*(Fintype.card ι:ℝ)*(Fintype.card κ:ℝ)*d⁻¹)*(M*N)+
    Real.sqrt α*((Fintype.card κ:ℝ)*((Real.pi*Real.sqrt Real.pi)⁻¹*d^(-2:ℤ))*(actualFiniteFieldL1 K F*N)+
      (Fintype.card ι:ℝ)*((Real.pi*Real.sqrt Real.pi)⁻¹*d^(-2:ℤ))*(M*actualFiniteFieldL1 L G)) at hE
  have hE':actualClosedCoreEnergy (K+L) H α hα≤(r+s)*(M*N)+A*d⁻¹+B*d^(-2:ℤ):=by
    unfold A B
    linarith only [hE]
  let x:=actualClosedCoreEnergy (K+L) H α hα /
      physicalFockGraphMass (physicalFockTruncatedGraph (K+L) H)
  have hx:x∈actualCompactFockRayleighValues (ι⊕κ) q α hα:=⟨K+L,H,hMass.symm ▸ hMN,rfl⟩
  have hInf:actualNeutralSpectralBottom (ι⊕κ) q α hα≤x:=csInf_le actual_core_rayleigh_bddBelow hx
  dsimp [x] at hInf
  rw [hMass] at hInf
  have hP:actualNeutralSpectralBottom (ι⊕κ) q α hα*(M*N)≤actualClosedCoreEnergy (K+L) H α hα:=
    (le_div_iff₀ hMN).mp hInf
  dsimp [ε] at hD
  nlinarith only [hP,hD,hE']

theorem actual_neutral_spectral_bottom_sum_subadditive (hq:0<q):
    actualNeutralSpectralBottom (ι⊕κ) q α hα≤actualNeutralSpectralBottom ι q α hα+
      actualNeutralSpectralBottom κ q α hα:=by
  by_contra! H
  let ε:ℝ:=(actualNeutralSpectralBottom (ι⊕κ) q α hα-
      actualNeutralSpectralBottom ι q α hα-actualNeutralSpectralBottom κ q α hα)/2
  have hε:0<ε:=by dsimp [ε];linarith
  have h₁:actualNeutralSpectralBottom ι q α hα<actualNeutralSpectralBottom ι q α hα+ε:=lt_add_of_pos_right _ hε
  have h₂:actualNeutralSpectralBottom κ q α hα<actualNeutralSpectralBottom κ q α hα+ε:=lt_add_of_pos_right _ hε
  obtain ⟨r,hr,hr'⟩:=exists_lt_of_csInf_lt (actual_frohlich_core_mass_nonempty (ι:=ι) (α:=α) (hα:=hα) hq) h₁
  obtain ⟨s,hs,hs'⟩:=exists_lt_of_csInf_lt (actual_frohlich_core_mass_nonempty (ι:=κ) (α:=α) (hα:=hα) hq) h₂
  have h:=actual_cluster_rayleigh_le r s hr hs
  dsimp [ε] at hr' hs'
  linarith
end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_rayleigh_le
#print axioms NeutralFrohlichFock.actual_neutral_spectral_bottom_sum_subadditive
