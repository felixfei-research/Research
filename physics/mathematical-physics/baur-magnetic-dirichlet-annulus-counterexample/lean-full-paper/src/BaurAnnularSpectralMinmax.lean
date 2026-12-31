import BaurDiskGraphApproximation
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Annular Rayleigh–Ritz upper bound from the standard physical
spectral form expansion, rather than assuming the variational
inequality itself. The actual annular L² Hilbert basis, Parseval and
dimension-three kernel argument are used explicitly. -/
set_option maxHeartbeats 7000000
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal BigOperators ComplexConjugate Topology
namespace BaurAnnulus
local instance : Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩
abbrev ActualAnnulusL2 (B:ℝ):=Lp ℂ 2 (actualExplicitMeasure B)

def actualAnnularCoefficient (B:ℝ) (e:HilbertBasis ℕ ℂ (ActualAnnulusL2 B))
    (f:ActualAnnulusL2 B) (n:ℕ):ℂ:=inner ℂ (e n) f

theorem actual_annular_coefficient_eq (B:ℝ) (e:HilbertBasis ℕ ℂ (ActualAnnulusL2 B))
    (f:ActualAnnulusL2 B) (n:ℕ):(e.repr f) n=actualAnnularCoefficient B e f n:=
  HilbertBasis.repr_apply_apply _ _ _

theorem actual_annular_coefficient_summable (B:ℝ) (e:HilbertBasis ℕ ℂ (ActualAnnulusL2 B))
    (f:ActualAnnulusL2 B):Summable (fun n:ℕ=>‖actualAnnularCoefficient B e f n‖^2):=by
  have h:=(e.repr f).property.summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,actual_annular_coefficient_eq] using h

theorem actual_annular_parseval (B:ℝ) (e:HilbertBasis ℕ ℂ (ActualAnnulusL2 B))
    (f:ActualAnnulusL2 B):(∑' n:ℕ,‖actualAnnularCoefficient B e f n‖^2)=‖f‖^2:=by
  have h:=lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) (e.repr f)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,actual_annular_coefficient_eq,LinearIsometryEquiv.norm_map] using h.symm

def actualAnnularFirstTwoMap (B:ℝ) (e:HilbertBasis ℕ ℂ (ActualAnnulusL2 B)):
    ActualAnnulusL2 B →ₗ[ℂ] (ℂ × ℂ) where
  toFun f:=(actualAnnularCoefficient B e f 0,actualAnnularCoefficient B e f 1)
  map_add' f g:=by
    simp [actualAnnularCoefficient,inner_add_right]
  map_smul' c f:=by
    simp [actualAnnularCoefficient,inner_smul_right]

theorem actual_annular_dimension_three_orthogonal (B:ℝ) (e:HilbertBasis ℕ ℂ (ActualAnnulusL2 B))
    (S:Submodule ℂ (ActualAnnulusL2 B)) (hS:Module.finrank ℂ S=3):
    ∃ f∈S,f≠0 ∧ actualAnnularCoefficient B e f 0=0 ∧ actualAnnularCoefficient B e f 1=0:=by
  let P:S→ₗ[ℂ] (ℂ × ℂ):=(actualAnnularFirstTwoMap B e).comp S.subtype
  by_contra h
  have hi:Function.Injective P:=by
    apply (injective_iff_map_eq_zero P).mpr
    intro v hv
    by_contra hne
    have hn:(v:ActualAnnulusL2 B)≠0:=fun he=>hne (Subtype.ext he)
    have h0:=congrArg Prod.fst hv
    have h1:=congrArg Prod.snd hv
    exact h ⟨(v:ActualAnnulusL2 B),v.property,hn,h0,h1⟩
  have hr:=LinearMap.finrank_range_of_inj hi
  have hl:=Submodule.finrank_le (LinearMap.range P)
  have hd:Module.finrank ℂ (ℂ × ℂ)=2:=by simp
  rw [hr,hS,hd] at hl
  omega

/-- Standard spectral resolution of the closed Dirichlet magnetic
form: an actual orthonormal eigenbasis of the physical annular L²,
ordered eigenvalues, and the form expansion for a weak-H¹ zero
extension. The latter includes the classical identification with
the smooth-annulus Dirichlet form closure. No min–max inequality is
postulated. -/
structure ActualAnnularSpectralForm (B:ℝ) where
  basis:HilbertBasis ℕ ℂ (ActualAnnulusL2 B)
  lam:ℕ→ℝ
  mono:Monotone lam
  form_expansion:∀ (f:ActualAnnulusL2 B) (U:ℂ→ℂ),
    ActualZeroExtensionWeakH1 (actualExplicitAnnulus B) U→
    U=ᵐ[actualExplicitMeasure B] (f:ℂ→ℂ)→
    Summable (fun n=>lam n*‖actualAnnularCoefficient B basis f n‖^2) ∧
    (∫ z,actualMagneticEnergyDensity B U z ∂actualExplicitMeasure B)=
      ∑' n,lam n*‖actualAnnularCoefficient B basis f n‖^2

theorem actual_annular_spectral_energy_lower (B:ℝ) (A:ActualAnnularSpectralForm B)
    (f:ActualAnnulusL2 B) (U:ℂ→ℂ)
    (hU:ActualZeroExtensionWeakH1 (actualExplicitAnnulus B) U)
    (hf:U=ᵐ[actualExplicitMeasure B] (f:ℂ→ℂ))
    (h0:actualAnnularCoefficient B A.basis f 0=0)
    (h1:actualAnnularCoefficient B A.basis f 1=0):
    A.lam 2*‖f‖^2≤∫ z,actualMagneticEnergyDensity B U z ∂actualExplicitMeasure B:=by
  obtain ⟨hs,hE⟩:=A.form_expansion f U hU hf
  have hp:=actual_annular_coefficient_summable B A.basis f
  rw [hE,←actual_annular_parseval B A.basis f,←tsum_mul_left]
  apply Summable.tsum_le_tsum _ (hp.mul_left _) hs
  intro n
  by_cases hn:2≤n
  · exact mul_le_mul_of_nonneg_right (A.mono hn) (sq_nonneg _)
  · have h:n=0∨n=1:=by omega
    rcases h with rfl|rfl
    · simp [h0]
    · simp [h1]

theorem actual_annular_minmax_of_spectral_form (B:ℝ) (A:ActualAnnularSpectralForm B)
    (γ:ℝ) (hTrial:ActualDirichletTrialUpper B γ):A.lam 2≤γ:=by
  obtain ⟨S,hS,hTrial⟩:=hTrial
  obtain ⟨f,hf,hne,h0,h1⟩:=actual_annular_dimension_three_orthogonal B A.basis S hS
  obtain ⟨U,hU,hAe,hE⟩:=hTrial f hf
  have hlo:=actual_annular_spectral_energy_lower B A f U hU hAe h0 h1
  exact le_of_mul_le_mul_right (hlo.trans hE) (sq_pos_of_pos (norm_pos_iff.mpr hne))

theorem actual_explicit_annular_spectral_form_upper (B:ℝ) (hB:0<B)
    (A:ActualAnnularSpectralForm B):A.lam 2<3*B:=by
  exact actual_explicit_annulus_spectral_upper B hB (A.lam 2) (actual_annular_minmax_of_spectral_form B A)

theorem actual_explicit_baur_counterexample_relative_form_graph (A:ActualAnnularSpectralForm (6*Real.pi))
    (ellDisk:ℝ) (D:ActualDiskSpectralGraphApprox (6*Real.pi) (by positivity) ellDisk):
    (volume:Measure ℂ).real (actualExplicitAnnulus (6*Real.pi))=1 ∧
    (volume:Measure ℂ).real (actualDiskDomain (6*Real.pi))=1 ∧ A.lam 2<ellDisk:=
  actual_explicit_baur_counterexample_relative_graph (A.lam 2) ellDisk
    (actual_annular_minmax_of_spectral_form _ A) D

#print axioms BaurAnnulus.actual_annular_coefficient_eq
#print axioms BaurAnnulus.actual_annular_coefficient_summable
#print axioms BaurAnnulus.actual_annular_parseval
#print axioms BaurAnnulus.actual_annular_dimension_three_orthogonal
#print axioms BaurAnnulus.actual_annular_spectral_energy_lower
#print axioms BaurAnnulus.actual_annular_minmax_of_spectral_form
#print axioms BaurAnnulus.actual_explicit_annular_spectral_form_upper
#print axioms BaurAnnulus.actual_explicit_baur_counterexample_relative_form_graph
end BaurAnnulus
