import LiebActualPhysicalTubeIntegratedBounds

/-! Actual shrinking physical spin-tube convergence. Strong fields give
all localized jet costs tending to zero because the geometric full
diagonal is a null set. The sole extra input is the original scaled
projected mass estimate (e.g. the antisymmetric relative-ball Poincare).
The retained, removed and deficit fields are the literal smooth cut. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "V" => ActualSpinFibre N s K

theorem actual_projected_physical_tube_cost_zero (hN : 0<N)
    (ell : ℕ→ℝ) (hL : Tendsto ell atTop (𝓝 0))
    (F : ℕ→X→V) (f : X→V) (hF : ∀ n,MemLp (F n) 2) (hf : MemLp f 2)
    (hS : Tendsto (fun n=>∫ x,‖F n x-f x‖^2) atTop (𝓝 0)) :
    Tendsto (fun n=>actualPhysicalTubeCost (ell n) (fun x=>actualSpinAllOneProjection (F n x))) atTop (𝓝 0) := by
  let P : V→L[ℝ] V := actualSpinAllOneProjection
  let U n x := P (F n x)
  let u x := P (f x)
  have hu := hf.continuousLinearMap_comp P
  have hU n := (hF n).continuousLinearMap_comp P
  have hD := actual_clm_L2_strong P F f hF hf hS
  have hZ : ∀ᵐ x : X ∂volume,actualPhysicalConfigRadius x=0→u x=0 := by
    filter_upwards [actual_physical_radius_ae_nonzero (d:=d) hN] with x hx
    exact fun h=>False.elim (hx h)
  exact actual_shrinking_tube_kinetic volume actualPhysicalConfigRadius actual_physical_radius_measurable
    actual_physical_radius_nonnegative ell hL u U hu.aestronglyMeasurable (fun n=>(hU n).aestronglyMeasurable)
    ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)
    (fun n=>(memLp_two_iff_integrable_sq_norm (hU n).aestronglyMeasurable).mp (hU n))
    (fun n=>(memLp_two_iff_integrable_sq_norm ((hU n).sub hu).aestronglyMeasurable).mp ((hU n).sub hu)) hD hZ

theorem actual_physical_spin_shrinking_graph (hN : 0<N)
    (Ω : Set X) (hΩ : IsOpen Ω)
    (v : ℕ→X→V) (w : ℕ→I→X→V) (v0 : X→V) (w0 : I→X→V)
    (h : ∀ n,ActualConfigSmoothDirichletGraph Ω (v n) (w n))
    (h0 : ActualConfigSmoothDirichletGraph Ω v0 w0)
    (ell : ℕ→ℝ) (hℓ : ∀ n,0<ell n) (hL : Tendsto ell atTop (𝓝 0))
    (hS : Tendsto (fun n=>∫ x,‖v n x-v0 x‖^2) atTop (𝓝 0))
    (hSd : ∀ i,Tendsto (fun n=>∫ x,‖w n i x-w0 i x‖^2) atTop (𝓝 0))
    (hScaled : Tendsto (fun n=>actualPhysicalTubeCost (ell n) (fun x=>actualSpinAllOneProjection (v n x))/(ell n)^2) atTop (𝓝 0)) :
    let B n := actualPhysicalSpinRemoved (ell n) (v n)
    let DB n := actualPhysicalSpinRemovedJet (ell n) (v n) (w n)
    let C n := actualPhysicalSpinDeficit (ell n) (v n)
    let DC n := actualPhysicalSpinDeficitJet (ell n) (v n) (w n)
    let G n := actualPhysicalSpinRetained (ell n) (v n)
    let DG n := actualPhysicalSpinRetainedJet (ell n) (v n) (w n)
    Tendsto (fun n=>∫ x,‖B n x‖^2) atTop (𝓝 0) ∧
    Tendsto (fun n=>(∫ x,‖B n x‖^2)/(ell n)^2) atTop (𝓝 0) ∧
    (∀ i,Tendsto (fun n=>∫ x,‖DB n i x‖^2) atTop (𝓝 0)) ∧
    Tendsto (fun n=>∫ x,‖G n x-v0 x‖^2) atTop (𝓝 0) ∧
    (∀ i,Tendsto (fun n=>∫ x,‖DG n i x-w0 i x‖^2) atTop (𝓝 0)) := by
  let B n := actualPhysicalSpinRemoved (ell n) (v n)
  let DB n := actualPhysicalSpinRemovedJet (ell n) (v n) (w n)
  let C n := actualPhysicalSpinDeficit (ell n) (v n)
  let DC n := actualPhysicalSpinDeficitJet (ell n) (v n) (w n)
  let M n := actualPhysicalTubeCost (ell n) (fun x=>actualSpinAllOneProjection (v n x))
  let D i n := actualPhysicalTubeCost (ell n) (fun x=>actualSpinAllOneProjection (w n i x))
  have hMem n := actual_config_Dirichlet_graph_memLp _ _ _ ((actual_Dirichlet_graph_smooth_equiv Ω hΩ _ _).mpr (h n))
  have hMem0 := actual_config_Dirichlet_graph_memLp _ _ _ ((actual_Dirichlet_graph_smooth_equiv Ω hΩ _ _).mpr h0)
  have hM : Tendsto M atTop (𝓝 0) := actual_projected_physical_tube_cost_zero hN ell hL v v0 (fun n=>(hMem n).1) hMem0.1 hS
  have hD i : Tendsto (D i) atTop (𝓝 0) := actual_projected_physical_tube_cost_zero hN ell hL
    (fun n=>w n i) (w0 i) (fun n=>(hMem n).2 i) (hMem0.2 i) (hSd i)
  have hVal n : (∫ x,‖B n x‖^2)≤M n ∧ (∫ x,‖C n x‖^2)≤M n :=
    actual_physical_tube_value_integral_bound Ω hΩ (v n) (w n) (h n) (ell n) (hℓ n)
  have hB : Tendsto (fun n=>∫ x,‖B n x‖^2) atTop (𝓝 0) :=
    squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) (fun n=>(hVal n).1) hM
  have hBsc : Tendsto (fun n=>(∫ x,‖B n x‖^2)/(ell n)^2) atTop (𝓝 0) :=
    squeeze_zero (fun _=>div_nonneg (integral_nonneg fun _=>sq_nonneg _) (sq_nonneg _))
      (fun n=>div_le_div_of_nonneg_right (hVal n).1 (sq_nonneg _)) hScaled
  have hC : Tendsto (fun n=>∫ x,‖C n x‖^2) atTop (𝓝 0) :=
    squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) (fun n=>(hVal n).2) hM
  obtain ⟨L,hLc,hJet⟩ := actual_physical_tube_jet_integral_bound (N:=N) (d:=d) (s:=s) (K:=K)
  have hBound i : Tendsto (fun n=>2*D i n+2*(L/ell n)^2*M n) atTop (𝓝 0) := by
    have h := ((hD i).const_mul 2).add (hScaled.const_mul (2*L^2))
    simp only [mul_zero,add_zero] at h
    apply h.congr'
    filter_upwards [] with n
    rw [div_pow]
    ring
  have hDB i : Tendsto (fun n=>∫ x,‖DB n i x‖^2) atTop (𝓝 0) :=
    squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _)
      (fun n=>(hJet Ω hΩ (v n) (w n) (h n) (ell n) (hℓ n) i).1) (hBound i)
  have hDC i : Tendsto (fun n=>∫ x,‖DC n i x‖^2) atTop (𝓝 0) :=
    squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _)
      (fun n=>(hJet Ω hΩ (v n) (w n) (h n) (ell n) (hℓ n) i).2) (hBound i)
  have hCmem n := actual_config_Dirichlet_graph_memLp _ _ _
    ((actual_Dirichlet_graph_smooth_equiv Ω hΩ _ _).mpr ((actual_physical_spin_tube_graphs Ω hΩ
      (v n) (w n) (h n) (ell n) (hℓ n)).2.1))
  have hRet : Tendsto (fun n=>∫ x,‖actualPhysicalSpinRetained (ell n) (v n) x-v0 x‖^2) atTop (𝓝 0) := by
    have hAdd := actual_memLp_add_strong v (fun n x=>-C n x) v0 (fun _=>0)
      (fun n=>(hMem n).1) (fun n=>(hCmem n).1.neg) hMem0.1 (MemLp.zero)
      hS (by simpa only [sub_zero,norm_neg] using hC)
    simpa only [actualPhysicalSpinRetained,C,sub_eq_add_neg,add_zero] using hAdd
  have hRetD i : Tendsto (fun n=>∫ x,‖actualPhysicalSpinRetainedJet (ell n) (v n) (w n) i x-w0 i x‖^2) atTop (𝓝 0) := by
    have hAdd := actual_memLp_add_strong (fun n=>w n i) (fun n x=>-DC n i x) (w0 i) (fun _=>0)
      (fun n=>(hMem n).2 i) (fun n=>((hCmem n).2 i).neg) (hMem0.2 i) (MemLp.zero)
      (hSd i) (by simpa only [sub_zero,norm_neg] using hDC i)
    simpa only [actualPhysicalSpinRetainedJet,DC,sub_eq_add_neg,add_zero] using hAdd
  exact ⟨hB,hBsc,hDB,hRet,hRetD⟩

#print axioms actual_projected_physical_tube_cost_zero
#print axioms actual_physical_spin_shrinking_graph
end LiebFiniteSpinSewing
