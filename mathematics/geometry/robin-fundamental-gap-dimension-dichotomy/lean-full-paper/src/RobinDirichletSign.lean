import RobinDirichletLocalEigen
import RobinLocalPDEPositive
import RobinGenericSimpleSpectrum
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
section Generic
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace X]
theorem generic_abs_mode_from_contraction (m : Measure X) (J : H→L[ℝ]Lp ℝ 2 m)
    {μ : ℝ} (hμ : 0<μ) (hMax : ∀ x,‖J x‖^2≤μ*‖x‖^2)
    (hAbs : ∀ v,∃ w,‖w‖≤‖v‖ ∧ J w=absLp m (J v))
    (v : H) (hv : endoGram J v=μ•v) :
    ∃ w : H,J w=absLp m (J v) ∧ endoGram J w=μ•w := by
  obtain ⟨w,hw,hM⟩:=hAbs v
  have hR : ‖J w‖^2=μ*‖w‖^2 := by
    have hE:=endo_gram_eigen_mass J hv
    apply le_antisymm (hMax w)
    rw [hM,absLp_norm,hE]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) hμ.le
  exact ⟨w,hM,top_mode_of_mass hμ hMax w hR⟩
end Generic
theorem robin_dirichlet_abs_mode (K : CenteredRegion 2) {μ : ℝ} (hμ : 0<μ)
    (hMax : ∀ x : robinDirichletSpace K,‖robinDirichletMass K x‖^2≤μ*‖x‖^2)
    (v : robinDirichletSpace K) (hv : endoGram (E:=robinDirichletSpace K) (F:=BulkL2 K.region.carrier) (robinDirichletMass K) v=μ•v) :
    ∃ w : robinDirichletSpace K,robinDirichletMass K w=absLp (BulkMeasure K.region.carrier) (robinDirichletMass K v) ∧
      endoGram (E:=robinDirichletSpace K) (F:=BulkL2 K.region.carrier) (robinDirichletMass K) w=μ•w :=
  generic_abs_mode_from_contraction (H:=robinDirichletSpace K) _ (robinDirichletMass K) hμ hMax
    (robin_dirichlet_absolute K) v hv
theorem robin_dirichlet_pos_mode (K : CenteredRegion 2) {μ : ℝ} (hμ : 0<μ)
    (v : robinDirichletSpace K) (hv : v≠0)
    (hE : endoGram (E:=robinDirichletSpace K) (F:=BulkL2 K.region.carrier) (robinDirichletMass K) v=μ•v)
    (hpos : ∀ᵐ z ∂BulkMeasure K.region.carrier,0≤robinDirichletMass K v z) :
    ∀ᵐ z ∂BulkMeasure K.region.carrier,0<robinDirichletMass K v z := by
  have hLam:=mode_nonnegative_eigenvalue (H:=robinDirichletSpace K) (F:=BulkL2 K.region.carrier) (robin_dirichlet_mass_le K) hμ hv hE
  have hV : v.val≠0:=fun h=>hv (Subtype.ext h)
  exact planar_rep_positive_mass_local K (robin_dirichlet_local_eigen K hμ v hE) hLam hV hpos
theorem robin_dirichlet_top_sign (K : CenteredRegion 2) {μ : ℝ} (hμ : 0<μ)
    (hMax : ∀ x : robinDirichletSpace K,‖robinDirichletMass K x‖^2≤μ*‖x‖^2)
    (x : robinDirichletSpace K) (hx0 : x≠0) (hx : endoGram (E:=robinDirichletSpace K) (F:=BulkL2 K.region.carrier) (robinDirichletMass K) x=μ•x) :
      (∀ᵐ z ∂BulkMeasure K.region.carrier,0<robinDirichletMass K x z) ∨
      (∀ᵐ z ∂BulkMeasure K.region.carrier,robinDirichletMass K x z<0) := by
  have hm : (BulkMeasure K.region.carrier) univ≠0 := by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (K.region.open_carrier.measure_pos volume K.region.nonempty).ne'
  exact generic_top_sign_definite (H:=robinDirichletSpace K) _ hm (robinDirichletMass K) μ
    (robin_dirichlet_abs_mode K hμ hMax) (robin_dirichlet_pos_mode K hμ) x hx0 hx
theorem robin_dirichlet_prefix_gap (K : CenteredRegion 2)
    (P : EndoEigenPrefix (E:=robinDirichletSpace K) (F:=BulkL2 K.region.carrier) (robinDirichletMass K) 2) :
    P.μ 1<P.μ 0 := by
  have hm : (BulkMeasure K.region.carrier) univ≠0 := by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (K.region.open_carrier.measure_pos volume K.region.nonempty).ne'
  exact prefix_top_gap_of_sign (H:=robinDirichletSpace K) _ hm _ P (fun x hx h=>robin_dirichlet_top_sign K (P.pos 0)
    (fun w=>P.maximal 0 w (fun j hj=>False.elim (by omega))) x hx h)
#print axioms generic_abs_mode_from_contraction
#print axioms robin_dirichlet_abs_mode
#print axioms robin_dirichlet_pos_mode
#print axioms robin_dirichlet_top_sign
#print axioms robin_dirichlet_prefix_gap
end RobinFull
