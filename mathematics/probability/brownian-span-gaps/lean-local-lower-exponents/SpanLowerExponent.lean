import SpanSectionFour
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace BrownianSpan

theorem power_lower_implies_eventual_log_exponent {f : ℝ→ℝ} {d m q η : ℝ}
    (hd : 0<d) (hm : 0<m) (hη : η<q)
    (hpow : ∀ ε∈Ioo 0 d,m*ε^(-q)≤f ε) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), η≤Real.log (f ε)/Real.log (1/ε) := by
  have hdom : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε∈Ioo 0 (min d 1) := by
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.2
    refine ⟨Iio (min d 1),isOpen_Iio.mem_nhds (lt_min hd zero_lt_one),?_⟩
    exact fun _ hx=>⟨hx.2,hx.1⟩
  have hs : Tendsto (fun ε : ℝ => -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hx := (hs.atTop_mul_const (sub_pos.2 hη)).eventually_ge_atTop (-Real.log m)
  filter_upwards [hdom,hx] with ε hε hL
  have hεd : ε<d := hε.2.trans_le (min_le_left _ _)
  have hε1 : ε<1 := hε.2.trans_le (min_le_right _ _)
  have hp : 0<m*ε^(-q) := mul_pos hm (Real.rpow_pos_of_pos hε.1 _)
  have h := Real.log_le_log hp (hpow _ ⟨hε.1,hεd⟩)
  rw [Real.log_mul hm.ne' ((Real.rpow_pos_of_pos hε.1 _).ne'),Real.rpow_def_of_pos hε.1,Real.log_exp] at h
  rw [Real.log_div one_ne_zero hε.1.ne',Real.log_one,zero_sub]
  apply (le_div_iff₀ (neg_pos.2 (Real.log_neg hε.1 hε1))).2
  nlinarith only [h,hL]

theorem partII_section4_actual_local_log_lower {W F : ℝ→ℝ} {A B dlo dhi ja jb l r c : ℝ}
    (hW : ContinuousOn W timeUnit) (D : SignLagWindow W F A B dlo dhi ja jb) (hF : Continuous F)
    (hlo : dlo<l) (hhi : r<dhi) (hc : 0<c)
    (hHolder : ∀ α : ℝ,0<α → α<1/2 → ∃ H≥0,∀ x y,|F x-F y|≤H*|x-y|^α)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hMass : 0<μ univ)
    (hLevel : ∀ᵐ z ∂μ,z∈Icc l r ∧ F z=0)
    (hEnergy : ∀ β : ℝ,0<β → β<1/2 → (∫⁻ z,levelPotential μ β z ∂μ)≠⊤)
    (hOsc : ∀ q : ℚ,0<q → ∀ᵐ z ∂μ,∀ᶠ n in atTop,∀ pos,oscillatesAt F c (q:ℝ) pos n z) :
    (1/2:ℝ≥0∞)≤dimH (realLagBoundary W ∩ Ioo ja jb) ∧
    ∀ η : ℝ,η<1/2 → ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ pos,
      η≤Real.log (Nat.card (LocalLongComponents W pos ε ja jb):ℝ)/Real.log (1/ε) := by
  obtain ⟨hD,hB⟩ := partII_section4_actual_local_lower hW D hF hlo hhi hc hHolder μ hMass hLevel hEnergy hOsc
  refine ⟨hD,?_⟩
  intro η hη
  let q := (max η 0+1/2)/2
  have hmax : max η 0<1/2 := max_lt hη (by norm_num)
  have hmax0 : 0≤max η 0 := le_max_right _ _
  have hq0 : 0<q := by dsimp [q]; linarith
  have hq : η<q := by have hh := le_max_left η 0; dsimp [q]; linarith
  have hq2 : q<1/2 := by dsimp [q]; linarith
  obtain ⟨d,m,hd,hm,hB⟩ := hB q hq0 hq2
  have h1 (pos : Bool) : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      η≤Real.log (Nat.card (LocalLongComponents W pos ε ja jb):ℝ)/Real.log (1/ε) :=
    power_lower_implies_eventual_log_exponent hd hm hq (fun ε hε=>hB ε hε pos)
  filter_upwards [h1 false,h1 true] with ε hn hp
  intro pos
  cases pos
  · exact hn
  · exact hp


def PrintedLocalComponents (W : ℝ→ℝ) (pos : Bool) (ε a b : ℝ) :=
  {C : LongComponents W pos ε // closure C.1 ⊆ Subtype.val ⁻¹' Ioo a b}

noncomputable def local_components_eq_printed (W : ℝ→ℝ) (pos : Bool) (ε a b : ℝ) :
    LocalLongComponents W pos ε a b ≃ PrintedLocalComponents W pos ε a b where
  toFun C := ⟨C.1.1,C.2⟩
  invFun C := ⟨⟨C.1,by
    obtain ⟨x,hx⟩ := (component_data C.1.2.1).1
    exact ⟨x,hx,C.2 (subset_closure hx)⟩⟩, C.2⟩
  left_inv C := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv C := by apply Subtype.ext; rfl

theorem printed_lower_count_eventual {W F : ℝ→ℝ} {A B dlo dhi ja jb l r c : ℝ}
    (hW : ContinuousOn W timeUnit) (D : SignLagWindow W F A B dlo dhi ja jb) (hF : Continuous F)
    (hlo : dlo<l) (hhi : r<dhi) (hc : 0<c)
    (hHolder : ∀ α : ℝ,0<α → α<1/2 → ∃ H≥0,∀ x y,|F x-F y|≤H*|x-y|^α)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hMass : 0<μ univ)
    (hLevel : ∀ᵐ z ∂μ,z∈Icc l r ∧ F z=0)
    (hEnergy : ∀ β : ℝ,0<β → β<1/2 → (∫⁻ z,levelPotential μ β z ∂μ)≠⊤)
    (hOsc : ∀ q : ℚ,0<q → ∀ᵐ z ∂μ,∀ᶠ n in atTop,∀ pos,oscillatesAt F c (q:ℝ) pos n z) :
    (1/2:ℝ≥0∞)≤dimH (realLagBoundary W ∩ Ioo ja jb) ∧
    ∀ η : ℝ,η<1/2 → ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ pos,
      η≤Real.log (Nat.card (PrintedLocalComponents W pos ε ja jb):ℝ)/Real.log (1/ε) := by
  have h := partII_section4_actual_local_log_lower hW D hF hlo hhi hc hHolder μ hMass hLevel hEnergy hOsc
  refine ⟨h.1,fun η hη=>?_⟩
  filter_upwards [h.2 η hη] with ε hε
  intro pos
  rw [← Nat.card_congr (local_components_eq_printed W pos ε ja jb)]
  exact hε pos

end BrownianSpan
