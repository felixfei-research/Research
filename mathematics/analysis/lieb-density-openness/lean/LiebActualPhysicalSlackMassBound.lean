import LiebActualInitialResidualDirichletRoot

/-! Original residual mass estimate on actual physical Lebesgue
configuration measure. Particle permutation invariance of squared
norm transports each weighted marginal to the first coordinate. -/
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)
local notation "V" => ActualSpinFibre N s K

def actualPhysicalPermute (σ : Equiv.Perm (Fin (N+1))) : X≃ᵐ X :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (N+1)=>E) σ).symm

theorem actual_physical_permute_apply (σ : Equiv.Perm (Fin (N+1))) (x : X) (i : Fin (N+1)) :
    actualPhysicalPermute σ x i=x (σ i) := rfl

theorem actual_physical_permute_measure (σ : Equiv.Perm (Fin (N+1))) :
    MeasurePreserving (actualPhysicalPermute σ : X→X) volume volume := by
  unfold actualPhysicalPermute
  have h := (measurePreserving_piCongrLeft (fun _ : Fin (N+1)=>(volume : Measure E)) σ).symm
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (N+1)=>E) σ)
  simpa only [←volume_pi] using h

theorem actual_physical_weighted_head_mass (p : E→ℝ) (v : X→V)
    (h : Integrable (fun x=>p (x 0)*‖v x‖^2)) :
    ((N+1:ℕ):ℝ)*(∫ x,p (x 0)*‖v x‖^2)=∫ x,p x*actualSpinPhysicalDensity v x := by
  let e := actualPhysicalConsSplit N d
  have he := actual_physical_cons_split_measure N d
  have hi := (he.integrable_comp_emb e.measurableEmbedding).mpr h
  have hEq := he.integral_comp e.measurableEmbedding (fun x=>p (x 0)*‖v x‖^2)
  change Integrable (fun z : E×Y=>p (e z 0)*‖v (e z)‖^2) ((volume : Measure E).prod volume) at hi
  change (∫ z : E×Y,p (e z 0)*‖v (e z)‖^2 ∂((volume : Measure E).prod volume))=_ at hEq
  have heq (z : E×Y) : e z=Fin.cons z.1 z.2 := by rcases z with ⟨x,y⟩; exact actual_physical_cons_split_apply x y
  simp_rw [heq,Fin.cons_zero] at hi hEq
  rw [←hEq,integral_prod _ hi,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [integral_const_mul,actualSpinPhysicalDensity]
  ring

theorem actual_physical_weighted_coordinate_transport (p : E→ℝ) (v : X→V)
    (hSym : ∀ σ : Equiv.Perm (Fin (N+1)),∀ᵐ x ∂volume,‖v (actualPhysicalPermute σ x)‖=‖v x‖) (j : Fin (N+1)) :
    (∫ x,p (x j)*‖v x‖^2)=∫ x,p (x 0)*‖v x‖^2 := by
  let σ := Equiv.swap (0:Fin (N+1)) j
  let e := actualPhysicalPermute (d:=d) σ
  have h := (actual_physical_permute_measure (d:=d) σ).integral_comp e.measurableEmbedding (fun x=>p (x 0)*‖v x‖^2)
  rw [←h]
  apply integral_congr_ae
  filter_upwards [hSym σ] with x hx
  simp [e,σ,actual_physical_permute_apply,Equiv.swap_apply_left,hx]

theorem actual_physical_all_kept_deficit (δ : ℝ) (r a : E→ℝ) (v : X→V)
    (hδ : 0≤δ) (hδ1 : δ≤1) (hr : ∀ x,0≤r x) (ha : ∀ x,0≤a x) (x : X) :
    ‖v x‖^2-‖actualPhysicalHeadKeptComponent δ r a v (fun _=>0) x‖^2≤
      ∑ j : Fin (N+1),(1-(slackTheta δ (r (x j)) (a (x j)))^2)*‖v x‖^2 := by
  let f (j : Fin (N+1)) := (slackTheta δ (r (x j)) (a (x j)))^2
  have h0 (j : Fin (N+1)) (hj : j∈Finset.univ) : 0≤f j := sq_nonneg _
  have h1 (j : Fin (N+1)) (hj : j∈Finset.univ) : f j≤1 := by
    have h := actual_slack_partition_bounds δ (r (x j)) (a (x j)) hδ hδ1 (hr _) (ha _)
    simpa only [f,one_pow] using (sq_le_sq₀ h.1 zero_le_one).mpr h.2.1
  have he : ‖actualPhysicalHeadKeptComponent δ r a v (fun _=>0) x‖^2=(∏ j,f j)*‖v x‖^2 := by
    simp only [actualPhysicalHeadKeptComponent,actualPhysicalSlackFactor,if_true,Fin.prod_univ_succ,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Finset.prod_pow,f]
  rw [he,←Finset.sum_mul]
  change ‖v x‖^2-(∏ j,f j)*‖v x‖^2≤(∑ j,(1-f j))*‖v x‖^2
  rw [show ‖v x‖^2-(∏ j,f j)*‖v x‖^2=(1-(∏ j,f j))*‖v x‖^2 by ring]
  exact mul_le_mul_of_nonneg_right (finite_product_deficit_le_sum Finset.univ f h0 h1) (sq_nonneg _)

#print axioms actual_physical_permute_apply
#print axioms actual_physical_permute_measure
#print axioms actual_physical_weighted_head_mass
#print axioms actual_physical_weighted_coordinate_transport
#print axioms actual_physical_all_kept_deficit
end LiebFiniteSpinSewing
