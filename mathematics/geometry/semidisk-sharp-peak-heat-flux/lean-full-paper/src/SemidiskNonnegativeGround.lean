import SemidiskAbsGraph
import SemidiskGroundPositiveEigenvalue
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

theorem nonnegative_mass_closed (f:ℕ→PlaneMass) (g:PlaneMass)
    (ht:Tendsto f atTop (𝓝 g)) (hf:∀ n,∀ᵐ z ∂(volume:Measure Point),0≤f n z) :
    ∀ᵐ z ∂(volume:Measure Point),0≤g z := by
  obtain ⟨φ,hφ,hlim⟩:=(tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have H : ∀ᵐ z ∂(volume:Measure Point),∀ n,0≤f n z := ae_all_iff.mpr hf
  filter_upwards [H,hlim] with z hz hl
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hl (fun n=>hz (φ n))

theorem exists_positive_max_sequence {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty) :
    ∃ v:ℕ→H10 Ω,(∀ n,‖v n‖≤1) ∧ (∀ n,∀ᵐ z ∂(volume:Measure Point),0≤mass Ω (v n) z) ∧
      Tendsto (fun n=>‖mass Ω (v n)‖) atTop (𝓝 ‖mass Ω‖) := by
  have hp:=mass_pos_norm ho hn
  obtain ⟨u,hu,hm⟩:=endo_compact_norm_attained (mass Ω) hp (mass_compact ho hb)
  obtain ⟨f,hf,hc,hs,hlim⟩:=smoothGraph_dense Ω u
  let x (n:ℕ):H10 Ω:=smoothGraph (f n) (hf n) (hc n) (hs n)
  have hx:Tendsto x atTop (𝓝 u):=hlim
  have hM:Tendsto (fun n=>‖mass Ω (x n)‖) atTop (𝓝 ‖mass Ω‖) := by
    rw [←hm]
    exact (continuous_norm.continuousAt.tendsto.comp ((mass Ω).continuous.continuousAt.tendsto.comp hx))
  have hchoice(n:ℕ):∃ k:ℕ,‖mass Ω (x n)‖-absDelta n < ‖mass Ω (absGraph (absDelta k) (absDelta_pos k) (f n) (hf n) (hc n) (hs n))‖ := by
    have H:=absGraph_mass_limit (f n) (hf n) (hc n) (hs n)
    exact (H.eventually (eventually_gt_nhds (show ‖mass Ω (x n)‖-absDelta n<‖mass Ω (x n)‖ by linarith [absDelta_pos n]))).exists
  choose k hk using hchoice
  let a (n:ℕ):H10 Ω:=absGraph (absDelta (k n)) (absDelta_pos (k n)) (f n) (hf n) (hc n) (hs n)
  let R (n:ℕ):ℝ:=max 1 ‖x n‖
  let v (n:ℕ):H10 Ω:=(R n)⁻¹ • a n
  have hR(n:ℕ):0<R n:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hRlim:Tendsto R atTop (𝓝 1) := by
    have H: Tendsto (fun n=>‖x n‖) atTop (𝓝 1) := by rw [←hu];exact continuous_norm.continuousAt.tendsto.comp hx
    simpa [R] using (tendsto_const_nhds (x:= (1:ℝ))).max H
  have hv(n:ℕ):‖v n‖≤1 := by
    dsimp [v]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hR n)),←div_eq_inv_mul]
    apply (div_le_iff₀ (hR n)).mpr
    rw [one_mul]
    exact (absGraph_norm_le (absDelta_pos (k n)) (f n) (hf n) (hc n) (hs n)).trans (le_max_right _ _)
  have hpos(n:ℕ):∀ᵐ z ∂(volume:Measure Point),0≤mass Ω (v n) z := by
    change ∀ᵐ z ∂(volume:Measure Point),0≤mass Ω ((R n)⁻¹ • a n) z
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul ((R n)⁻¹) (mass Ω (a n)),absGraph_nonneg (absDelta_pos (k n)) (f n) (hf n) (hc n) (hs n)] with z hz hp
    rw [hz];exact mul_nonneg (inv_nonneg.mpr (hR n).le) hp
  refine ⟨v,hv,hpos,?_⟩
  have hLT:Tendsto (fun n=>(‖mass Ω (x n)‖-absDelta n)/R n) atTop (𝓝 ‖mass Ω‖) := by
    simpa using (hM.sub absDelta_tendsto).div hRlim (by norm_num)
  have hlow(n:ℕ):(‖mass Ω (x n)‖-absDelta n)/R n≤‖mass Ω (v n)‖ := by
    dsimp [v];rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hR n)),←div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hk n).le (hR n).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLT tendsto_const_nhds hlow
    (fun n=>((mass Ω).le_opNorm (v n)).trans (by simpa using mul_le_mul_of_nonneg_left (hv n) (norm_nonneg (mass Ω))))

theorem nonnegative_max_vector {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty) :
    ∃ u:H10 Ω,‖u‖=1 ∧ ‖mass Ω u‖=‖mass Ω‖ ∧
      (∀ᵐ z ∂(volume:Measure Point),0≤mass Ω u z) := by
  obtain ⟨v,hv,hpos,hlim⟩:=exists_positive_max_sequence ho hb hn
  obtain ⟨y,φ,hφ,hy⟩:=mass_compact ho hb v ⟨1,hv⟩
  have hY:‖y‖=‖mass Ω‖:=tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hy) (hlim.comp hφ.tendsto_atTop)
  obtain ⟨w,ψ,hψ,hw,hwlim⟩:=endo_hilbert_weak_subseq (v∘φ) 1 (fun n=>hv (φ n))
  have hM:Tendsto (fun n=>mass Ω (v (φ (ψ n)))) atTop (𝓝 y):=hy.comp hψ.tendsto_atTop
  have hEq:mass Ω w=y := by
    let L := (InnerProductSpace.toDual ℝ PlaneMass) (mass Ω w-y)
    have hA:=hwlim (L.comp (mass Ω))
    have hB:=L.continuous.continuousAt.tendsto.comp hM
    have H : L (mass Ω w)=L y:=tendsto_nhds_unique hA hB
    have h0:L (mass Ω w-y)=0:=by rw [map_sub,H,sub_self]
    change ⟪mass Ω w-y,mass Ω w-y⟫_ℝ=0 at h0
    rw [real_inner_self_eq_norm_sq] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hmax:‖mass Ω w‖=‖mass Ω‖:=hEq ▸ hY
  have hN:‖w‖=1 := by
    apply le_antisymm hw
    have H:‖mass Ω‖*1≤‖mass Ω‖*‖w‖:=by calc ‖mass Ω‖*1=‖mass Ω w‖ := by rw [mul_one,hmax]
      _≤‖mass Ω‖*‖w‖ := (mass Ω).le_opNorm w
    exact (mul_le_mul_iff_right₀ (mass_pos_norm ho hn)).mp H
  refine ⟨w,hN,hmax,?_⟩
  rw [hEq]
  exact nonnegative_mass_closed _ _ hM (fun n=>hpos (φ (ψ n)))

#print axioms nonnegative_mass_closed
#print axioms exists_positive_max_sequence
#print axioms nonnegative_max_vector
end SemidiskPhysical
