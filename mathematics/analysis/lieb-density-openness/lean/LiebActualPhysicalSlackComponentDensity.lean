import LiebActualPhysicalSpinDensityRoot

/-! The literal finite head-kept slack-component partition (3),(4)
on the actual Cartesian configuration spin Hilbert fibre. Component
marginal integrability is derived from their L² graph or from bounded
multipliers, rather than assumed for each fibre. -/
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
local notation "Q" => (Fin N→Fin 2)

def actualPhysicalSlackFactor (δ : ℝ) (r a : E→ℝ) (i : Fin 2) (x : E) :=
  if i=0 then slackTheta δ (r x) (a x) else slackH δ (r x) (a x)

def actualPhysicalHeadKeptComponent (δ : ℝ) (r a : E→ℝ) (v : X→V) (β : Q) (x : X) : V :=
  (slackTheta δ (r (x 0)) (a (x 0))*∏ j : Fin N,actualPhysicalSlackFactor δ r a (β j) (x j.succ)) • v x

theorem actual_physical_head_kept_partition (δ : ℝ) (r a : E→ℝ) (v : X→V)
    (hδ : 0≤δ) (hδ1 : δ≤1) (hr : ∀ x,0≤r x) (ha : ∀ x,0≤a x) (x : X) :
    (∑ β : Q,‖actualPhysicalHeadKeptComponent δ r a v β x‖^2)=
      (slackTheta δ (r (x 0)) (a (x 0)))^2*‖v x‖^2 := by
  let θ := slackTheta δ (r (x 0)) (a (x 0))
  let P (β : Q) := ∏ j : Fin N,(actualPhysicalSlackFactor δ r a (β j) (x j.succ))^2
  have hP : ∑ β : Q,P β=1 := by
    unfold P
    calc
      _=∏ j : Fin N,∑ i : Fin 2,(actualPhysicalSlackFactor δ r a i (x j.succ))^2 :=
        (Fintype.prod_sum (fun (j : Fin N) (i : Fin 2)=>(actualPhysicalSlackFactor δ r a i (x j.succ))^2)).symm
      _=1 := by
        apply Finset.prod_eq_one
        intro j _
        rw [Fin.sum_univ_two]
        simpa [actualPhysicalSlackFactor] using
          (actual_slack_partition_bounds δ (r (x j.succ)) (a (x j.succ)) hδ hδ1 (hr _) (ha _)).2.2.2.2.1
  have hEq (β : Q) : ‖actualPhysicalHeadKeptComponent δ r a v β x‖^2=θ^2*P β*‖v x‖^2 := by
    dsimp [actualPhysicalHeadKeptComponent,θ,P]
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,Finset.prod_pow]
  simp_rw [hEq]
  rw [←Finset.sum_mul,←Finset.mul_sum,hP,mul_one]

theorem actual_physical_slack_component_density_sum (δ : ℝ) (r a : E→ℝ) (v : X→V)
    (hδ : 0≤δ) (hδ1 : δ≤1) (hr : ∀ x,0≤r x) (ha : ∀ x,0≤a x)
    (hV : ∀ β : Q,MemLp (actualPhysicalHeadKeptComponent δ r a v β) 2) :
    ∀ᵐ x ∂volume,(∑ β : Q,actualSpinPhysicalDensity (actualPhysicalHeadKeptComponent δ r a v β) x)=
      (slackTheta δ (r x) (a x))^2*actualSpinPhysicalDensity v x := by
  let U := actualPhysicalHeadKeptComponent δ r a v
  have hI : ∀ᵐ x : E ∂volume,∀ β : Q,Integrable (fun y : Y=>‖U β (Fin.cons x y)‖^2) := by
    rw [ae_all_iff]
    intro β
    exact actual_spin_density_slice (U β) (hV β)
  filter_upwards [hI] with x hx
  change (∑ β : Q,((N+1:ℕ):ℝ)*(∫ y : Y,‖U β (Fin.cons x y)‖^2))=
    (slackTheta δ (r x) (a x))^2*(((N+1:ℕ):ℝ)*(∫ y : Y,‖v (Fin.cons x y)‖^2))
  rw [←Finset.mul_sum,←integral_finset_sum _ (fun β _=>hx β)]
  have he (y : Y) : (∑ β : Q,‖U β (Fin.cons x y)‖^2)=
      (slackTheta δ (r x) (a x))^2*‖v (Fin.cons x y)‖^2 := by
    simpa only [U,Fin.cons_zero] using actual_physical_head_kept_partition δ r a v hδ hδ1 hr ha (Fin.cons x y)
  simp_rw [he]
  rw [integral_const_mul]
  ring

theorem actual_physical_initial_residual_identity (δ : ℝ) (r a : E→ℝ) (v : X→V)
    (hδ : 0≤δ) (hδ1 : δ≤1) (hr : ∀ x,0≤r x) (ha : ∀ x,0≤a x)
    (hDensity : ∀ᵐ x ∂volume,(r x)^2=actualSpinPhysicalDensity v x)
    (hV : ∀ β : Q,MemLp (actualPhysicalHeadKeptComponent δ r a v β) 2) :
    ∀ᵐ x ∂volume,(a x)^2-actualSpinPhysicalDensity (actualPhysicalHeadKeptComponent δ r a v (fun _=>0)) x=
      (slackB δ (r x) (a x))^2+∑ β ∈ Finset.univ.erase (fun _ : Fin N=>(0:Fin 2)),
        actualSpinPhysicalDensity (actualPhysicalHeadKeptComponent δ r a v β) x := by
  classical
  filter_upwards [hDensity,actual_physical_slack_component_density_sum δ r a v hδ hδ1 hr ha hV] with x hx hs
  have hE := Finset.sum_erase_add (Finset.univ : Finset Q)
    (fun β=>actualSpinPhysicalDensity (actualPhysicalHeadKeptComponent δ r a v β) x)
    (Finset.mem_univ (fun _ : Fin N=>(0:Fin 2)))
  have hB := (actual_slack_partition_bounds δ (r x) (a x) hδ hδ1 (hr x) (ha x)).2.2.2.2.2.2.2.2
  rw [hx] at hB
  linarith only [hE,hs,hB]

#print axioms actual_physical_head_kept_partition
#print axioms actual_physical_slack_component_density_sum
#print axioms actual_physical_initial_residual_identity
end LiebFiniteSpinSewing
