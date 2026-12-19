import SpanActualLocalLower
import SpanInterpolate
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace BrownianSpan

theorem rational_oscillation_to_real {F : ℝ→ℝ} {μ : Measure ℝ} {c γ : ℝ}
    (hγ : 0<γ)
    (h : ∀ q : ℚ,0<q → ∀ᵐ z ∂μ,∀ᶠ n in atTop,∀ pos,oscillatesAt F c (q:ℝ) pos n z) :
    ∀ᵐ z ∂μ,∀ᶠ n in atTop,∀ pos,oscillatesAt F c γ pos n z := by
  obtain ⟨q,hq,hqγ⟩ := exists_rat_btwn hγ
  filter_upwards [h q (by exact_mod_cast hq)] with z hz
  filter_upwards [hz] with n hn
  intro pos
  obtain ⟨k,hk,hk',hm⟩ := hn pos
  exact ⟨k,hk,hk'.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)),hm⟩

/-- Section 4 of Part II, applied to one affine copy supplied by Sections 2–3.
The hypotheses are the original finite-energy level measure and the two
dyadic sign oscillations in every late proportional block. -/
theorem partII_section4_actual_local_lower {W F : ℝ→ℝ} {A B dlo dhi ja jb l r c : ℝ}
    (hW : ContinuousOn W timeUnit) (D : SignLagWindow W F A B dlo dhi ja jb) (hF : Continuous F)
    (hlo : dlo<l) (hhi : r<dhi) (hc : 0<c)
    (hHolder : ∀ α : ℝ,0<α → α<1/2 → ∃ H≥0,∀ x y,|F x-F y|≤H*|x-y|^α)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hMass : 0<μ univ)
    (hLevel : ∀ᵐ z ∂μ,z∈Icc l r ∧ F z=0)
    (hEnergy : ∀ β : ℝ,0<β → β<1/2 → (∫⁻ z,levelPotential μ β z ∂μ)≠⊤)
    (hOsc : ∀ q : ℚ,0<q → ∀ᵐ z ∂μ,∀ᶠ n in atTop,∀ pos,oscillatesAt F c (q:ℝ) pos n z) :
    (1/2:ℝ≥0∞)≤dimH (realLagBoundary W ∩ Ioo ja jb) ∧
    ∀ q : ℝ,0<q → q<1/2 → ∃ d m : ℝ, 0<d ∧ 0<m ∧
      ∀ ε∈Ioo 0 d,∀ pos,m*ε^(-q)≤(Nat.card (LocalLongComponents W pos ε ja jb):ℝ) := by
  have key (q : ℝ) (hq : 0<q) (hq2 : q<1/2) :
      ∃ α : ℝ≥0, q<α ∧ (α:ℝ≥0∞)≤dimH (realLagBoundary W ∩ Ioo ja jb) ∧
      ∃ d m : ℝ, 0<d ∧ 0<m ∧
        ∀ ε∈Ioo 0 d,∀ pos,m*ε^(-q)≤(Nat.card (LocalLongComponents W pos ε ja jb):ℝ) := by
    let α : ℝ≥0 := ⟨(q+1/2)/2,by linarith⟩
    have ha : 0<(α:ℝ) := by change 0<(q+1/2)/2; linarith
    have ha2 : (α:ℝ)<1/2 := by change (q+1/2)/2<1/2; linarith
    have hqa : q<(α:ℝ) := by change q<(q+1/2)/2; linarith
    have hgap : 0<2*(α:ℝ)^2-q := by
      change 0<2*((q+1/2)/2)^2-q
      nlinarith only [sq_pos_of_ne_zero (show q-1/2≠0 by linarith)]
    let γ := (2*(α:ℝ)^2-q)/2
    have hγ : 0<γ := half_pos hgap
    have hsharp : q*(1+γ)<2*(α:ℝ)^2 := by
      have hg := mul_le_of_le_one_left hγ.le (show q≤1 by linarith)
      dsimp [γ] at hg ⊢
      nlinarith only [hg,hgap]
    obtain ⟨H,hH,hHold⟩ := hHolder α ha ha2
    obtain ⟨hdim,K,R,hK,hR,hcount⟩ := actual_local_span_lower_bounds hW D hF hlo hhi ha hγ hc hH hHold
      (NNReal.coe_pos.1 ha) hMass hLevel (hEnergy _ ha ha2) (rational_oscillation_to_real hγ hOsc)
    let k := (1+γ)*Real.log 2/(2*(α:ℝ))
    let s := (α:ℝ)*Real.log 2
    let C := |A| * R
    have hk : 0<k := div_pos (mul_pos (by linarith) (Real.log_pos (by norm_num))) (by positivity)
    have hs : 0<s := mul_pos ha (Real.log_pos (by norm_num))
    have hC : 0<C := mul_pos (abs_pos.2 D.slope) hR
    have hpow : q≤s/k := by
      apply (le_div_iff₀ hk).2
      unfold k s
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0<2*(α:ℝ))]
      have hh := mul_le_mul_of_nonneg_right hsharp.le (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
      convert hh using 1 <;> ring
    have hcnt : ∀ᶠ n : ℕ in atTop, ∀ pos,
        K*Real.exp (s*(n:ℝ))≤(Nat.card (LocalLongComponents W pos (C*Real.exp (-k*n)) ja jb):ℝ)+2 := by
      filter_upwards [hcount] with n hn
      intro pos
      have h₁ : s*(n:ℝ)=(α:ℝ)*(n:ℝ)*Real.log 2 := by dsimp [s]; ring
      have h₂ : C*Real.exp (-k*(n:ℝ))=|A| * marginRadius R α γ n := by
        unfold C k marginRadius
        rw [mul_assoc]
        congr 2
        ring
      rw [h₁,h₂]
      exact hn pos
    obtain ⟨d,m,hd,hm,hE⟩ := inverse_count_geometric hW hC hK hk hs hcnt
    refine ⟨α,hqa,hdim,min d 1,m,lt_min hd zero_lt_one,hm,?_⟩
    intro ε hε pos
    have hεd : ε<d := hε.2.trans_le (min_le_left _ _)
    have hε1 : ε≤1 := hε.2.le.trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε.1 hε1
      (by simpa [neg_div] using neg_le_neg hpow)) hm.le).trans (hE _ ⟨hε.1,hεd⟩ pos)
  refine ⟨?_,fun q hq hq2=>?_⟩
  · apply le_of_forall_lt_imp_le_of_dense
    intro t ht
    have htf : t≠⊤ := ne_top_of_lt ht
    have hHalf : (1/2:ℝ≥0∞)≠⊤ := by norm_num
    have hR := (ENNReal.toReal_lt_toReal htf hHalf).2 ht
    have hR' : t.toReal<1/2 := by simpa using hR
    let q := (t.toReal+1/2)/2
    have hq : 0<q := by dsimp [q]; linarith [ENNReal.toReal_nonneg (a:=t)]
    have hq2 : q<1/2 := by dsimp [q]; linarith
    obtain ⟨α,hqa,hda,_⟩ := key q hq hq2
    have htq : t.toReal≤(α:ℝ) := by dsimp [q] at hqa; linarith
    exact (((ENNReal.toReal_le_toReal htf ENNReal.coe_ne_top).1 (by simpa using htq))).trans hda
  · obtain ⟨α,_,_,h⟩ := key q hq hq2
    exact h

end BrownianSpan
