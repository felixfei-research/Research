import LiebActualH1BosonSurjectivity

/-! The literal scope of Theorem 1 and Corollary 2 of the finite-spin
density-lifting manuscript, stated for the original complex auxiliary
Hilbert space (realified with its unchanged norm). The wave state has
the finite spin-index tensor basis as its finite Cartesian spin fibre.
No nontriviality or unit-direction existence is left as a separate
assumption beyond the original nonzero auxiliary Hilbert space. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing

universe u v w

structure ActualDensityManuscriptConclusion {S : Type u} {R : Type v}
    [TopologicalSpace S] [TopologicalSpace R] (p:S→R) : Prop where
  forward : Continuous p
  lift : ∃ T:S×R→S, Continuous T ∧ (∀ x y,p (T (x,y))=y) ∧ (∀ x,T (x,p x)=x)
  openMap : IsOpenMap p
  globalSection : ∃ g:R→S,Continuous g ∧ Function.RightInverse g p
  fibreContractibility : ∀ b:R,∃ x0:{x:S // p x=b},
    ∃ C:{x:S // p x=b}×Set.Icc (0:ℝ) 1→{x:S // p x=b},Continuous C ∧
      (∀ x,C (x,⟨0,by norm_num⟩)=x) ∧ ∀ x,C (x,⟨1,by norm_num⟩)=x0

theorem actual_manuscript_homotopy_lift {S : Type u} {R : Type v}
    [TopologicalSpace S] [TopologicalSpace R] (p:S→R) (hp:ActualDensityManuscriptConclusion p)
    {A : Type w} [TopologicalSpace A] (g:A→S) (h:A×Set.Icc (0:ℝ) 1→R)
    (hg:Continuous g) (hh:Continuous h) (h0:∀ a,h (a,⟨0,by norm_num⟩)=p (g a)) :
    ∃ H:A×Set.Icc (0:ℝ) 1→S,Continuous H ∧ (∀ a,H (a,⟨0,by norm_num⟩)=g a) ∧
      ∀ a i,p (H (a,i))=h (a,i) := by
  obtain ⟨T,hT,hR,hD⟩:=hp.lift
  exact actual_parametric_section_homotopy_lift p T hT hR hD _ g h hg hh h0

variable {m d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
local instance : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K
local notation "E" => (Fin (d+1)→ℝ)
local notation "Sminus" => ActualFermionState m d s K
local notation "Splus" => ActualBosonState m d s K
local notation "R" => ActualDensityState m d

theorem actual_complex_auxiliary_unit_exists : ∃ u:K,‖u‖=1 := by
  obtain ⟨k,hk⟩:=exists_ne (0:K)
  refine ⟨(‖k‖⁻¹:ℝ) • k,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]

theorem actual_complex_manuscript_fermion {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty) :
    ActualDensityManuscriptConclusion (actualDensityMap (m:=m) (s:=s) (K:=K) hΩ) := by
  obtain ⟨u,hu⟩:=actual_complex_auxiliary_unit_exists (K:=K)
  have hMain:=actual_H1_fermionic_density_lifting_theorem (m:=m) (s:=s) hΩ u hu
  obtain ⟨T,hT,hR,hD,hO⟩:=hMain.2
  exact ⟨hMain.1,⟨T,hT,hR,hD⟩,hO,actual_H1_fermion_continuous_section hΩ hne u hu,
    fun b=>actual_H1_fermionic_density_fibres_contractible hΩ hne u hu b⟩

theorem actual_complex_manuscript_boson (hD:2<(m+1)*(d+1)) {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty) :
    ActualDensityManuscriptConclusion (actualBosonicDensityMap (m:=m) (s:=s) (K:=K) hΩ) := by
  obtain ⟨u,hu⟩:=actual_complex_auxiliary_unit_exists (K:=K)
  have hMain:=actual_H1_bosonic_density_lifting_theorem (m:=m) (s:=s) hD hΩ u hu
  obtain ⟨T,hT,hR,hdiag,hO⟩:=hMain.2
  exact ⟨hMain.1,⟨T,hT,hR,hdiag⟩,hO,actual_H1_boson_continuous_section hD hΩ hne u hu,
    fun b=>actual_H1_bosonic_density_fibres_contractible hD hΩ hne u hu b⟩

theorem actual_complex_manuscript_main {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty) :
    ActualDensityManuscriptConclusion (actualDensityMap (m:=m) (s:=s) (K:=K) hΩ) ∧
    (2<(m+1)*(d+1)→ActualDensityManuscriptConclusion (actualBosonicDensityMap (m:=m) (s:=s) (K:=K) hΩ)) :=
  ⟨actual_complex_manuscript_fermion hΩ hne,fun hD=>actual_complex_manuscript_boson hD hΩ hne⟩

#print axioms actual_manuscript_homotopy_lift
#print axioms actual_complex_auxiliary_unit_exists
#print axioms actual_complex_manuscript_fermion
#print axioms actual_complex_manuscript_boson
#print axioms actual_complex_manuscript_main
end LiebFiniteSpinSewing
