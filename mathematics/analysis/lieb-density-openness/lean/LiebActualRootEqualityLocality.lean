import LiebActualWeightedProductJetStrong

/-! For two actual scalar Sobolev root graphs the Cartesian jets agree
almost everywhere on their equality set. This removes the branch
ambiguity of the literal min and positive-slack B formulas. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)
theorem actual_root_equality_jet_locality (r s : ActualPhysicalRootApprox d) (j : J) :
    ∀ᵐ x : E ∂volume, (r.f x = s.f x) → (r.df j x = s.df j x) := by
  let e := actualSingletonParticleEquiv d
  have hp := actual_singleton_particle_measure (d:=d)
  let R := r.singletonConfig
  let S := s.singletonConfig
  let F := R.add (S.mapCLM (-ContinuousLinearMap.id ℝ ℝ))
  have h := actual_configuration_Hilbert_jet_locality F (0,j)
  have hz := (hp.symm e).quasiMeasurePreserving.ae h
  filter_upwards [hz] with x hx he
  have hv : F.value (e.symm x)=0 := by
    change r.f (e (e.symm x))+(-ContinuousLinearMap.id ℝ ℝ) (s.f (e (e.symm x)))=0
    simp [he]
  have hj := hx hv
  change r.df j (e (e.symm x))+(-ContinuousLinearMap.id ℝ ℝ) (s.df j (e (e.symm x)))=0 at hj
  simpa only [MeasurableEquiv.apply_symm_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.id_apply,←sub_eq_add_neg,sub_eq_zero] using hj
#print axioms actual_root_equality_jet_locality
end LiebFiniteSpinSewing
