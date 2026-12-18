import RKExactSeriesAssembly

namespace RKUniform
open Set
open scoped BigOperators InnerProductSpace ContDiff NNReal
noncomputable section
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

structure SpatiallySeparatedRKLevel
    (A : Tableau n) (u : H) (h r : ℝ) (α : ℝ≥0) (C : Set (ℝ × H)) where
  a : ℝ
  b : ℝ
  apos : 0 < a
  ale : a ≤ b
  Y : Fin n → H
  P : Fin n → H
  F : ℝ × H → H
  smooth : ContDiff ℝ 1 F
  lip : LipschitzWith α F
  supBound : ∀ z, ‖F z‖ ≤ (α:ℝ)
  support : ∀ z, z ∉ C → F z=0
  sem : ∀ t x, ⟪x,F (t,x)⟫_ℝ ≤ 0
  sites : ∀ i : Fin n, Y i = u ∨ (a ≤ ‖Y i-u‖ ∧ ‖Y i-u‖ ≤ b)
  stages : ∀ i, Y i = u + h • ∑ j,A.a i j • P j
  sample_exact : ∀ i, F (A.c i*h,Y i)=P i
  growth : ‖u‖ < ‖u+h • ∑ i,A.b i • P i‖
  vanishes : ∀ t x, (∀ i, r ≤ dist t (A.c i*h) ∨
    (A.c i=0 ∧ (‖x-u‖ ≤ a ∨ b ≤ ‖x-u‖))) → F (t,x)=0

theorem glue_nested_supported_RK_levels
    (A : Tableau n) (u : H) (h r : ℕ → ℝ)
    (α : ℕ → ℝ≥0) (lim : ℝ≥0) (C : Set (ℝ × H)) (hC : IsCompact C)
    (hSum : Summable (fun k => (α k : ℝ))) (hLim : (∑' k, (α k : ℝ)) ≤ (lim : ℝ))
    (hWindow : ∀ j k, j ≠ k → ∀ i s, A.c i ≠ 0 →
      r j ≤ dist (A.c s*h k) (A.c i*h j))
    (hInitWindow : ∀ j i, A.c i ≠ 0 → r j ≤ dist 0 (A.c i*h j))
    (hBuild : ∀ (k : ℕ) (cap : ℝ), 0 < cap →
      ∃ W : SpatiallySeparatedRKLevel A u (h k) (r k) (α k) C, W.b < cap) :
    ∃ f : ℝ × H → H, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ LipschitzWith lim f ∧
      (∀ t x, ⟪x,f (t,x)⟫_ℝ ≤ 0) ∧ f (0,u)=0 ∧
      ∀ k, ‖u‖ < ‖step A 0 (h k) u (fun t x => f (t,x))‖ := by
  classical
  let L (k : ℕ) := SpatiallySeparatedRKLevel A u (h k) (r k) (α k) C
  let Z : ∀ k, L k := fun k =>
    Nat.rec (motive := L)
      (Classical.choose (hBuild 0 1 zero_lt_one))
      (fun j prev => Classical.choose (hBuild (j+1) prev.a prev.apos)) k
  have hs (j : ℕ) : (Z (j+1)).b < (Z j).a :=
    Classical.choose_spec (hBuild (j+1) (Z j).a (Z j).apos)
  have ha : StrictAnti (fun j => (Z j).a) :=
    strictAnti_nat_of_succ_lt (fun j => ((Z (j+1)).ale).trans_lt (hs j))
  have hs' (j k : ℕ) (hjk : j < k) : (Z k).b < (Z j).a := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    exact (hs l).trans_le (ha.antitone (show j ≤ l by omega))
  have hNo (j k : ℕ) (hjk : j ≠ k) (s : Fin n) :
      (Z j).F (A.c s*h k,(Z k).Y s)=0 := by
    apply (Z j).vanishes
    intro i
    by_cases hi : A.c i=0
    · refine Or.inr ⟨hi,?_⟩
      rcases (Z k).sites s with h | ⟨h₁,h₂⟩
      · left
        simpa [h] using (Z j).apos.le
      · rcases lt_or_gt_of_ne hjk with hj | hk
        · exact Or.inl (h₂.trans (hs' j k hj).le)
        · exact Or.inr ((hs' k j hk).le.trans h₁)
    · exact Or.inl (hWindow j k hjk i s hi)
  have hZ0 (k : ℕ) : (Z k).F (0,u)=0 := by
    apply (Z k).vanishes
    intro i
    by_cases hi : A.c i=0
    · exact Or.inr ⟨hi,Or.inl (by simpa using (Z k).apos.le)⟩
    · exact Or.inl (hInitWindow k i hi)
  exact glue_exact_step_samples_into_one_field A u h
    (fun k => (Z k).Y) (fun k => (Z k).P) (fun k => (Z k).F) α lim C hC hSum hLim
    (fun k => (Z k).smooth) (fun k => (Z k).lip) (fun k => (Z k).supBound)
    (fun k => (Z k).support) (fun k => (Z k).sem) hZ0 (fun k => (Z k).stages)
    (fun k => (Z k).sample_exact) hNo (fun k => (Z k).growth)

end
end RKUniform


namespace RKExactExtension
open Filter Set
open scoped BigOperators Topology ContDiff NNReal
noncomputable section

theorem cutoff_slice_budget_for_small_positive_amplitude
    (L Λ B₀ R₀ Q K CT m : ℝ) (hL : L < Λ)
    (hR₀ : 0 < R₀) :
    ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < δ ∧
      L + m*(2*L*δ^2)*(K/(δ*R₀)) + CT*(2*(δ*B₀)+m*(2*L*δ^2)) +
      (δ^2*Q)*(1+2*K/(δ*R₀)) < Λ := by
  let B (δ : ℝ) :=
    L + m*(2*L*δ)*(K/R₀) + CT*(2*(δ*B₀)+m*(2*L*δ^2)) +
    Q*(δ^2+δ*(2*K/R₀))
  have hB : Continuous B := by dsimp [B]; fun_prop
  have h0 : B 0 < Λ := by simpa [B] using hL
  have hsmall : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), B δ < Λ := mem_nhdsWithin_of_mem_nhds (hB.continuousAt.eventually (Iio_mem_nhds h0) :
    ∀ᶠ δ : ℝ in 𝓝 0, B δ < Λ)
  filter_upwards [self_mem_nhdsWithin,hsmall] with δ hδ hsm
  have hd : 0 < δ := hδ
  refine ⟨hd,?_⟩
  have hE : L + m*(2*L*δ^2)*(K/(δ*R₀)) + CT*(2*(δ*B₀)+m*(2*L*δ^2)) +
      (δ^2*Q)*(1+2*K/(δ*R₀)) = B δ := by
    dsimp [B]
    field_simp [ne_of_gt hd,ne_of_gt hR₀] <;> ring
  rw [hE]
  exact hsm

theorem inner_shell_avoids_all_nonzero_finite_sites
    {I H : Type*} [Fintype I] [NormedAddCommGroup H]
    (X : I → H) (u : H) (b : ℝ) (hb : 0 < b)
    (hx : ∀ i, ‖X i-u‖ ≤ b/2) :
    ∃ a : ℝ, 0 < a ∧ a < b ∧
      ∀ i, X i=u ∨ (2*a ≤ ‖X i-u‖ ∧ ‖X i-u‖ ≤ b/2) := by
  classical
  have he (i : I) : ∀ᶠ a : ℝ in 𝓝 0, X i=u ∨ 2*a ≤ ‖X i-u‖ := by
    by_cases h : X i=u
    · exact Filter.Eventually.of_forall (fun _ => Or.inl h)
    · have hp : 0 < ‖X i-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      have hcont : Continuous (fun a : ℝ => 2*a) := by fun_prop
      have hv : ∀ᶠ a : ℝ in 𝓝 0, 2*a < ‖X i-u‖ :=
        hcont.continuousAt.eventually (Iio_mem_nhds (by simpa using hp))
      exact hv.mono (fun _ ha => Or.inr ha.le)
  have hh : ∀ᶠ a : ℝ in nhdsWithin 0 (Ioi 0), 0 < a ∧ a < b ∧
      ∀ i, X i=u ∨ 2*a ≤ ‖X i-u‖ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb),
      mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr he)] with a ha hab hsites
    exact ⟨ha,hab,hsites⟩
  obtain ⟨a,ha,hab,hX⟩ := hh.exists
  exact ⟨a,ha,hab,fun i => (hX i).imp_right (fun hl => ⟨hl,hx i⟩)⟩

end
end RKExactExtension


namespace RKExactExtension
open Filter Set
open scoped Topology
noncomputable section

theorem choose_level_spatial_budget (α m K KT r : ℝ)
    (hα : 0 < α) (hm : 0 ≤ m) (hK : 0 ≤ K) (hKT : 0 ≤ KT) (hr : 0 < r) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ B, 0 ≤ B → B ≤ Λ →
      m*(B+Λ) ≤ α ∧
      m*((1+K)^2*Λ+2*K*(B+Λ/4)+(KT/r)*(B+Λ)) ≤ α := by
  let L₁ (w : ℝ) := m*(w+w)
  let L₂ (w : ℝ) := m*((1+K)^2*w+2*K*(w+w/4)+(KT/r)*(w+w))
  have h₁ : Continuous L₁ := by dsimp [L₁]; fun_prop
  have h₂ : Continuous L₂ := by dsimp [L₂]; fun_prop
  have h₀₁ : L₁ 0 < α := by simpa [L₁] using hα
  have h₀₂ : L₂ 0 < α := by simpa [L₂] using hα
  have he : ∀ᶠ w : ℝ in nhdsWithin 0 (Ioi 0), 0 < w ∧ L₁ w < α ∧ L₂ w < α := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (h₁.continuousAt.eventually (Iio_mem_nhds h₀₁)),
      mem_nhdsWithin_of_mem_nhds (h₂.continuousAt.eventually (Iio_mem_nhds h₀₂))] with w ha hb hc
    exact ⟨ha,hb,hc⟩
  obtain ⟨Λ,hΛ,h₁Λ,h₂Λ⟩ := he.exists
  refine ⟨Λ,hΛ,fun B _ hB => ⟨?_,?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left (add_le_add_right hB Λ) hm).trans h₁Λ.le
  · exact (mul_le_mul_of_nonneg_left
      (add_le_add
        (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right hB _) (by positivity)) _)
        (mul_le_mul_of_nonneg_left (add_le_add_right hB _) (by positivity))) hm).trans h₂Λ.le

end
end RKExactExtension
