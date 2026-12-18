import TFIMWittenTiltedGradient
namespace SignedTFIM
open Submodule
open scoped InnerProductSpace
variable {H K T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [AddCommGroup T] [Module ℝ T]

theorem massGraph_norm_bound (u : T →ₗ[ℝ] H) (D : T →ₗ[ℝ] K)
    (s : ℝ) (hs : s ≠ 0) (f : H) (a : WithLp 2 (H × K))
    (ha : a ∈ (LinearMap.range (scaledEnergyGraph u D s)).topologicalClosure)
    (h : ∀ t, s * ⟪a.fst,u t⟫_ℝ + ⟪a.snd,D t⟫_ℝ = ⟪f,u t⟫_ℝ) :
    ‖s • a‖ ≤ ‖f‖ := by
  let L := LinearMap.range (scaledEnergyGraph u D s)
  let w := WithLp.toLp 2 (s⁻¹ • f,(0:K))
  have hC : IsClosed {z : WithLp 2 (H × K) | ⟪a,z⟫_ℝ = ⟪w,z⟫_ℝ} :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  have hPre : (L : Set (WithLp 2 (H × K))) ⊆ {z | ⟪a,z⟫_ℝ = ⟪w,z⟫_ℝ} := by
    rintro _ ⟨t,rfl⟩
    change ⟪a,scaledEnergyGraph u D s t⟫_ℝ = ⟪w,scaledEnergyGraph u D s t⟫_ℝ
    rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
    change ⟪a.fst,s • u t⟫_ℝ + ⟪a.snd,D t⟫_ℝ =
      ⟪s⁻¹ • f,s • u t⟫_ℝ + ⟪(0:K),D t⟫_ℝ
    simp only [real_inner_smul_left,real_inner_smul_right,inner_zero_left,add_zero]
    rw [h t, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  have hProj := closure_minimal hPre hC ha
  change ⟪a,a⟫_ℝ = ⟪w,a⟫_ℝ at hProj
  have hn : ‖a‖^2 ≤ ‖w‖*‖a‖ := by
    rw [← real_inner_self_eq_norm_sq, hProj]
    exact real_inner_le_norm _ _
  have hA : ‖a‖ ≤ ‖w‖ := by
    by_cases h : ‖a‖ = 0
    · rw [h]; exact norm_nonneg _
    · have hp : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
      by_contra! hb
      nlinarith [mul_pos (sub_pos.mpr hb) hp]
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |s| *‖w‖ := mul_le_mul_of_nonneg_left hA (abs_nonneg _)
    _ = ‖f‖ := by
      rw [show w = WithLp.toLp 2 (s⁻¹ • f,(0:K)) by rfl, WithLp.norm_toLp_fst 2 H K,
        norm_smul, Real.norm_eq_abs, ← mul_assoc, ← abs_mul, mul_inv_cancel₀ hs, abs_one, one_mul]

theorem massValue_norm_bound (u : T →ₗ[ℝ] H) (D : T →ₗ[ℝ] K)
    (s : ℝ) (hs : s ≠ 0) (f : H) (a : WithLp 2 (H × K))
    (ha : a ∈ (LinearMap.range (scaledEnergyGraph u D s)).topologicalClosure)
    (h : ∀ t, s * ⟪a.fst,u t⟫_ℝ + ⟪a.snd,D t⟫_ℝ = ⟪f,u t⟫_ℝ) :
    ‖s • a.fst‖ ≤ ‖f‖ := (WithLp.norm_fst_le H (s • a)).trans (massGraph_norm_bound u D s hs f a ha h)

#print axioms massGraph_norm_bound
#print axioms massValue_norm_bound

open Filter Set
open scoped Topology

theorem weakZero_normBounded_spanClosure {A : Type*} (l : Filter A)
    (u : A → H) (B : ℝ) (hB : ∀ a, ‖u a‖ ≤ B)
    (S : Set H) (hs : ∀ g ∈ S, Tendsto (fun a => ⟪u a,g⟫_ℝ) l (𝓝 0))
    (g : H) (hg : g ∈ (Submodule.span ℝ S).topologicalClosure) :
    Tendsto (fun a => ⟪u a,g⟫_ℝ) l (𝓝 0) := by
  have hSpan (v) (hv : v ∈ Submodule.span ℝ S) :
      Tendsto (fun a => ⟪u a,v⟫_ℝ) l (𝓝 0) := by
    refine Submodule.span_induction (fun v hv => hs v hv) ?_ ?_ ?_ hv
    · simpa using tendsto_const_nhds
    · intro x y _ _ hx hy
      simpa only [inner_add_right, add_zero] using hx.add hy
    · intro c x _ hx
      simpa only [real_inner_smul_right, mul_zero] using tendsto_const_nhds.mul hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := max 1 B
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  obtain ⟨v,hv,hgv⟩ := Metric.mem_closure_iff.mp hg (ε/(2*C)) (by positivity)
  have hlim := Metric.tendsto_nhds.mp (hSpan v hv) (ε/2) (by positivity)
  filter_upwards [hlim] with a ha
  rw [dist_zero_right] at ha ⊢
  rw [dist_eq_norm] at hgv
  have hDel : ‖⟪u a,g-v⟫_ℝ‖ < ε/2 := by
    calc
      _ ≤ ‖u a‖ * ‖g-v‖ := norm_inner_le_norm _ _
      _ ≤ C * ‖g-v‖ := mul_le_mul_of_nonneg_right ((hB a).trans (le_max_right ..)) (norm_nonneg _)
      _ < C * (ε/(2*C)) := mul_lt_mul_of_pos_left hgv hC
      _ = _ := by field_simp
  calc
    _ = ‖⟪u a,v⟫_ℝ+⟪u a,g-v⟫_ℝ‖ := by rw [inner_sub_right]; ring_nf
    _ ≤ ‖⟪u a,v⟫_ℝ‖+‖⟪u a,g-v⟫_ℝ‖ := norm_add_le _ _
    _ < ε := by linarith

#print axioms weakZero_normBounded_spanClosure
end SignedTFIM
