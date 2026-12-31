import SteklovActualSmoothNegative
import SteklovSmoothFunctionPlane
noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 3000000
def SteklovSmoothNegativePlane (Ω : Set Plane) (t : ℝ) (d : ℕ) : Prop :=
  ∃ f : Fin d→steklovSmoothFunctions, ∀ a : Fin d→ℝ,a≠0→
    steklovSmoothActualEnergy Ω (∑ i,a i • f i : steklovSmoothFunctions).val <
    t*steklovSmoothActualTrace Ω (∑ i,a i • f i : steklovSmoothFunctions).val

theorem steklov_energy_core_range (K : DiameterAlignedBody) :
    steklovEnergyCore K=LinearMap.range (steklovSmoothEnergyMap K) := by
  ext x; constructor
  · intro hx
    change ((steklovEnergyEquiv K).symm x).val∈steklovSmoothCore K at hx
    obtain ⟨f,hf,h⟩:=hx
    refine ⟨⟨f,hf⟩,?_⟩
    change steklovEnergyEquiv K (steklovSmoothH1Map K ⟨f,hf⟩)=x
    apply (steklovEnergyEquiv K).symm.injective
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact Subtype.ext h.symm
  · rintro ⟨f,rfl⟩
    change ((steklovEnergyEquiv K).symm (steklovEnergyEquiv K (steklovSmoothH1Map K f))).val∈steklovSmoothCore K
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨f.val,f.property,rfl⟩

theorem steklov_actual_negative_plane_of_eigen_lt (K : DiameterAlignedBody) (n : ℕ) {t : ℝ}
    (ht : steklovActualEigenvalue K n<t) :
    SteklovSmoothNegativePlane K.carrier t (n+1) := by
  have ht0 := (steklov_actual_eigenvalue_nonneg K n).trans_lt ht
  let S:=steklovActualSpectralData K
  let c:=(1+t)⁻¹
  have hc:0≤c:=by unfold c;positivity
  have hμ : c<S.μ n := by
    have hp:=S.positive n
    change (S.μ n)⁻¹-1<t at ht
    have H0 : (S.μ n)⁻¹<1+t:=by linarith
    exact inv_lt_of_inv_lt₀ hp H0
  obtain ⟨w,hw,hQ⟩:=steklov_approx_negative_plane (d:=n+1) (by omega) (steklovEnergyCore K)
    (steklov_energy_core_dense K) (steklovEnergyTrace K) (steklov_energy_trace_norm K)
    (fun i=>S.v i) (S.orthonormal.comp Fin.val Fin.val_injective) hc hμ
    (steklov_actual_energy_prefix_lower K n)
  have hW (i : Fin (n+1)) : ∃ f,steklovSmoothEnergyMap K f=w i := by
    have H:=hw i
    rw [steklov_energy_core_range] at H
    exact H
  choose f hf using hW
  refine ⟨f,fun a ha=>?_⟩
  let g:=∑ i,a i • f i
  have H := hQ a ha
  have hG : steklovSmoothEnergyMap K g=∑ i,a i • w i := by
    simp [g,map_sum,map_smul,hf]
  rw [←hG,steklov_smooth_actual_norm_sum,←steklov_smooth_actual_trace_norm] at H
  change (1+t)⁻¹*(_+_)<_ at H
  rw [inv_mul_eq_div] at H
  have H' := (div_lt_iff₀ (by positivity : 0<1+t)).mp H
  change steklovSmoothActualEnergy _ g.val<t*steklovSmoothActualTrace _ g.val
  nlinarith only [H']

theorem steklov_actual_eigen_lt_of_negative_plane (K : DiameterAlignedBody) (n : ℕ) {t : ℝ}
    (h : SteklovSmoothNegativePlane K.carrier t (n+1)) :
    steklovActualEigenvalue K n<t := by
  obtain ⟨f,hF⟩:=h
  by_contra! hT
  let v (j : Fin n):=steklovTraceMap K (steklovActualEigenfunction K j).val
  let L : (Fin (n+1)→ℝ)→ₗ[ℝ](Fin n→ℝ):=
    { toFun := fun a j=>∑ i,a i*⟪v j,steklovTraceMap K (steklovSmoothH1Map K (f i)).val⟫_ℝ
      map_add' := by intro a b;funext j;simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intro a b;funext j;simp [Finset.mul_sum,mul_assoc] }
  obtain ⟨a,ha,hL⟩:=endo_codim_fin_kernel (show n<n+1 by omega) L
  let g:=∑ i,a i • f i
  have hG (j : Fin n) : ⟪v j,steklovTraceMap K (steklovSmoothH1Map K g).val⟫_ℝ=0 := by
    let T:steklovSmoothFunctions→ₗ[ℝ]SteklovTraceL2 K :=
      (steklovTraceMap K).toLinearMap.comp ((steklovH1 K).subtype.comp (steklovSmoothH1Map K))
    change ⟪v j,T g⟫_ℝ=0
    unfold g
    rw [map_sum,inner_sum]
    simp only [map_smul,real_inner_smul_right]
    exact congrFun hL j
  have H:=steklov_actual_eigen_complement K n (steklovSmoothH1Map K g) hG
  rw [←steklov_smooth_actual_energy_norm] at H
  have hTr : steklovSmoothActualTrace K.carrier g.val=‖steklovTraceMap K (steklovSmoothH1Map K g).val‖^2 := by
    rw [steklov_smooth_actual_trace_norm]; exact congrArg (fun x=>‖x‖^2) (steklov_energy_trace_actual K (steklovSmoothH1Map K g))
  rw [←hTr] at H
  have hPos : 0≤steklovSmoothActualTrace K.carrier g.val:=by rw [hTr];positivity
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hT hPos).trans (sub_nonneg.mp H))) (hF a ha)

theorem steklov_actual_negative_plane_iff (K : DiameterAlignedBody) (n : ℕ) (t : ℝ) :
    SteklovSmoothNegativePlane K.carrier t (n+1) ↔ steklovActualEigenvalue K n<t :=
  ⟨steklov_actual_eigen_lt_of_negative_plane K n,steklov_actual_negative_plane_of_eigen_lt K n⟩
#print axioms steklov_actual_negative_plane_iff
end SharpSteklov
