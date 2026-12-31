import BaurFormInfiniteDimension
import BaurEigenPrefixMinmax
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace BaurAnnulus
set_option maxHeartbeats 1800000

def baurPhysicalFormFromGraph (B:ℝ) {Ω:Set ℂ} (Z:BaurPlaneAmbient) (hZ:Z∈baurMagH10 B Ω):
    baurFormSpace B Ω :=
  ⟨baurHilbertEquiv.symm Z,by
    change baurHilbertEquiv (baurHilbertEquiv.symm Z)∈baurMagH10Submodule B Ω
    rw [ContinuousLinearEquiv.apply_symm_apply];exact hZ⟩

theorem baur_form_from_graph_class (B:ℝ) {Ω:Set ℂ} (Z:BaurPlaneAmbient) (hZ:Z∈baurMagH10 B Ω):
    baurFormClass (baurPhysicalFormFromGraph B Z hZ)=Z:=baurHilbertEquiv.apply_symm_apply Z

theorem baur_form_class_sum {B:ℝ} {Ω:Set ℂ} {n:ℕ} (x:Fin n→baurFormSpace B Ω) (c:Fin n→ℂ):
    baurFormClass (∑ i,c i•x i)=∑ i,c i•baurFormClass (x i) := by
  let L:=baurHilbertEquiv.toContinuousLinearMap.comp (baurFormSpace B Ω).subtypeL
  change L (∑ i,c i•x i)=∑ i,c i•L (x i)
  simp [map_sum]

theorem baur_form_mass_energy {B:ℝ} {Ω:Set ℂ} (hΩ:IsOpen Ω) (x:baurFormSpace B Ω):
    baurMagMass (baurFormClass x)=‖baurFormInclusion B hΩ.measurableSet x‖^2 ∧
    baurMagEnergy (baurFormClass x)=‖x‖^2-‖baurFormInclusion B hΩ.measurableSet x‖^2 := by
  have H:=baur_form_norm_mass_energy hΩ.measurableSet x
  constructor
  · rfl
  · change ‖x‖^2=‖baurFormInclusion B hΩ.measurableSet x‖^2+baurMagEnergy (baurFormClass x) at H
    linarith

def baurPhysicalEigenvalue (B:ℝ) {Ω:Set ℂ} (hΩ:IsOpen Ω) (n:ℕ):ℝ :=
  baurMinmaxRate (E:=baurFormSpace B Ω) (F:=baurPhysicalState Ω) (baurFormInclusion B hΩ.measurableSet) n

theorem baur_physical_eigen_prefix (B:ℝ) {Ω:Set ℂ} (hΩ:IsOpen Ω) (hne:Ω.Nonempty)
    {R:ℝ} (hR:0<R) (hBound:∀ z∈Ω,‖z‖<R) (n:ℕ):
    Nonempty (BaurEigenPrefix (E:=baurFormSpace B Ω) (F:=baurPhysicalState Ω) (baurFormInclusion B hΩ.measurableSet) n) :=
  baur_eigen_prefix_nonempty (E:=baurFormSpace B Ω) (F:=baurPhysicalState Ω) _
    (baur_form_inclusion_injective B hΩ.measurableSet)
    (baur_physical_form_seqcompact B hΩ hR hBound) (baur_form_infinite_dimensional B hΩ hne) n

theorem baur_physical_eigenvalue_eq (B:ℝ) {Ω:Set ℂ} (hΩ:IsOpen Ω) {k:ℕ}
    (P:BaurEigenPrefix (E:=baurFormSpace B Ω) (F:=baurPhysicalState Ω) (baurFormInclusion B hΩ.measurableSet) (k+1)):
    baurPhysicalEigenvalue B hΩ (k+1)=1/P.μ (Fin.last k)-1 :=
  baur_prefix_minmax (E:=baurFormSpace B Ω) (F:=baurPhysicalState Ω) P

theorem baur_physical_eigenvalue_attains (B:ℝ) {Ω:Set ℂ} (hΩ:IsOpen Ω) (hne:Ω.Nonempty)
    {R:ℝ} (hR:0<R) (hBound:∀ z∈Ω,‖z‖<R) (k:ℕ):
    ∃ x:baurPhysicalState Ω,x≠0 ∧
      baurFriedrichsGraph (E:=baurFormSpace B Ω) (F:=baurPhysicalState Ω) (baurPhysicalFormData B hΩ) x ((baurPhysicalEigenvalue B hΩ (k+1):ℂ)•x) := by
  obtain ⟨P⟩:=baur_physical_eigen_prefix B hΩ hne hR hBound (k+1)
  let A:=baurPhysicalFormData B hΩ
  let hP:BaurEigenPrefix (E:=baurFormSpace B Ω) (F:=baurPhysicalState Ω) A.J (k+1):=P
  have H:=baur_eigen_prefix_physical (E:=baurFormSpace B Ω) (F:=baurPhysicalState Ω) (A:=A) hP (Fin.last k)
  rw [baur_physical_eigenvalue_eq B hΩ P]
  exact ⟨A.J (P.v (Fin.last k)),H.1,H.2⟩

#print axioms baur_physical_eigen_prefix
#print axioms baur_physical_eigenvalue_eq
#print axioms baur_physical_eigenvalue_attains
end BaurAnnulus
