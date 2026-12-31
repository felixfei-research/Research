import SteklovDenseNegativePlane
import SteklovActualSpectrum
noncomputable section
open Set Filter MeasureTheory Metric
open scoped InnerProductSpace Topology
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 3000000

def steklovEnergyCore (K : DiameterAlignedBody) : Submodule ℝ (steklovEnergySpace K) :=
  (steklovSmoothCore K).comap ((steklovH1 K).subtype.comp (steklovEnergyEquiv K).symm.toLinearEquiv.toLinearMap)

theorem steklov_energy_core_dense (K : DiameterAlignedBody) : Dense (steklovEnergyCore K : Set (steklovEnergySpace K)) := by
  intro x
  let u:=(steklovEnergyEquiv K).symm x
  have hu : u.val∈closure (steklovSmoothCore K : Set (SteklovGraph K)) := u.property
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨g,hg,hDist⟩:=Metric.mem_closure_iff.mp hu ε hε
  let v : steklovH1 K:=⟨g,Submodule.le_topologicalClosure _ hg⟩
  let w:=steklovEnergyEquiv K v
  have hw : w∈steklovEnergyCore K := by
    change ((steklovEnergyEquiv K).symm w).val ∈ steklovSmoothCore K
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hg
  refine ⟨w,hw,?_⟩
  have hx : steklovEnergyEquiv K u=x := (steklovEnergyEquiv K).apply_symm_apply x
  rw [←hx]
  change dist (steklovEnergyEquiv K u) (steklovEnergyEquiv K v)<ε
  rw [dist_eq_norm,←map_sub]
  have H : ‖steklovEnergyEquiv K (u-v)‖≤‖u.val-v.val‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    change ‖steklovEnergyMap K (u.val-v.val)‖^2≤‖u.val-v.val‖^2
    rw [steklov_energy_norm_sq,steklov_graph_norm_identity]
    nlinarith only [sq_nonneg ‖steklovMassMap K (u.val-v.val)‖]
  exact H.trans_lt (by simpa [dist_eq_norm,v] using hDist)

theorem steklov_actual_energy_prefix_lower (K : DiameterAlignedBody) (n : ℕ)
    (a : Fin (n+1)→ℝ) :
    (steklovActualSpectralData K).μ n*(∑ i,a i ^2)≤
      ‖steklovEnergyTrace K (∑ i,a i • (steklovActualSpectralData K).v i)‖^2 := by
  let S:=steklovActualSpectralData K
  have hO : Orthonormal ℝ (fun i : Fin (n+1)=>S.v i) := S.orthonormal.comp Fin.val Fin.val_injective
  let J:=steklovEnergyTrace K
  let w:=∑ i,a i • S.v i
  change S.μ n*(∑ i,a i ^2)≤‖J w‖^2
  rw [←real_inner_self_eq_norm_sq]
  have H : ⟪J w,J w⟫_ℝ=∑ i : Fin (n+1),S.μ i*a i^2 := by
    calc
      _ = ∑ i : Fin (n+1), ⟪J (a i • S.v i),J w⟫_ℝ := by rw [←sum_inner,←map_sum]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,real_inner_smul_left,S.weak]
        have HI : ⟪S.v i,w⟫_ℝ=a i := by
          unfold w
          rw [inner_sum]
          have H (j : Fin (n+1)) : ⟪S.v i,S.v j⟫_ℝ = if i=j then 1 else 0 := orthonormal_iff_ite.mp hO i j
          rw [Finset.sum_eq_single i]
          · change ⟪(S.v i).val,a i • (S.v i).val⟫_ℝ=a i
            rw [real_inner_smul_right]
            change a i*⟪S.v i,S.v i⟫_ℝ=a i
            rw [H,if_pos rfl,mul_one]
          · intro j _ hj
            change ⟪(S.v i).val,a j • (S.v j).val⟫_ℝ=0
            rw [real_inner_smul_right]
            change a j*⟪S.v i,S.v j⟫_ℝ=0
            rw [H,if_neg (Ne.symm hj),mul_zero]
          · simp
        rw [HI]
        ring

  rw [H,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right
    (S.ordered (show (i:ℕ)≤n by omega)) (sq_nonneg _))
#print axioms steklov_energy_core_dense
#print axioms steklov_actual_energy_prefix_lower
end SharpSteklov
