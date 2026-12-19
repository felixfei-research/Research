import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Basic

open Set Filter Topology
namespace BrownianSpanGlobal

def lag (p : ℝ × ℝ) : ℝ := p.2 - p.1

def pairs (W : ℝ → ℝ) : Set (ℝ × ℝ) :=
  (Icc 0 1 ×ˢ Icc 0 1) ∩ {p | p.1 ≤ p.2} ∩ {p | W p.1 = W p.2}

lemma lag_cont : Continuous lag := continuous_snd.sub continuous_fst

lemma compact_pairs {W : ℝ → ℝ} (hW : Continuous W) : IsCompact (pairs W) := by
  exact ((isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_fst continuous_snd)).inter_right
    (isClosed_eq (hW.comp continuous_fst) (hW.comp continuous_snd))

/-- Every equality pair with lag sufficiently close to a unique lag extremizer
lies in the chosen open relative window. This handles both directions of the cut. -/
theorem near_cut_pairs_inside {W : ℝ → ℝ} (hW : Continuous W)
    {cut : Set ℝ} (hc : IsClosed cut) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    {l : ℝ} {p₀ : ℝ × ℝ} (hpV : p₀ ∈ V)
    (hu : ∀ p ∈ pairs W, lag p = l → p = p₀) :
    ∃ δ > 0, ∀ p ∈ pairs W, lag p ∈ cut → |lag p - l| < δ → p ∈ V := by
  let bad := (pairs W ∩ lag ⁻¹' cut) ∩ Vᶜ
  have hb : IsCompact bad :=
    ((compact_pairs hW).inter_right (hc.preimage lag_cont)).inter_right hV.isClosed_compl
  have hi : IsClosed (lag '' bad) := (hb.image lag_cont).isClosed
  have hl : l ∉ lag '' bad := by
    rintro ⟨p, hp, hpl⟩
    exact hp.2 (hu p hp.1.1 hpl ▸ hpV)
  have hn : (lag '' bad)ᶜ ∈ 𝓝 l := hi.isOpen_compl.mem_nhds hl
  obtain ⟨δ, hd, hs⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨δ, hd, ?_⟩
  intro p hp hpc hpd
  by_contra h
  have hx : lag p ∈ Metric.ball l δ := by simpa [Real.dist_eq] using hpd
  exact hs hx ⟨p, ⟨⟨hp, hpc⟩, h⟩, rfl⟩

def spans (W : ℝ → ℝ) := lag '' pairs W

theorem rationalCut_extremizer_in_window {S : Set ℝ} (hS : IsCompact S)
    {x a b : ℝ} (hx : x ∈ frontier S) (hx0 : 0 < x) (hx1 : x < 1)
    (hJ : x ∈ Ioo a b) :
    ∃ (q : ℚ) (l : ℝ), (q : ℝ) ∈ Ioo 0 1 ∧ (q : ℝ) ∉ S ∧ l ∈ Ioo a b ∧
      (IsGreatest (S ∩ Iic (q : ℝ)) l ∨ IsLeast (S ∩ Ici (q : ℝ)) l) := by
  rw [frontier_eq_closure_inter_closure, hS.isClosed.closure_eq] at hx
  rcases hJ with ⟨ha,hb⟩
  let r := min (min (x-a) (b-x)) (min x (1-x))
  have hr : 0 < r := by exact lt_min (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)) (lt_min hx0 (sub_pos.mpr hx1))
  obtain ⟨y, hyS, hy⟩ := Metric.mem_closure_iff.mp hx.2 r hr
  have hyJ : y ∈ Ioo a b ∩ Ioo (0:ℝ) 1 := by
    rw [Real.dist_eq,abs_lt] at hy
    rcases hy with ⟨hyL,hyR⟩
    dsimp [r] at *
    have h1 : min (min (x-a) (b-x)) (min x (1-x)) ≤ x-a :=
      (min_le_left _ _).trans (min_le_left _ _)
    have h2 : min (min (x-a) (b-x)) (min x (1-x)) ≤ b-x :=
      (min_le_left _ _).trans (min_le_right _ _)
    have h3 : min (min (x-a) (b-x)) (min x (1-x)) ≤ x :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h4 : min (min (x-a) (b-x)) (min x (1-x)) ≤ 1-x :=
      (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨⟨by linarith, by linarith⟩,⟨by linarith,by linarith⟩⟩
  have ho : IsOpen (Sᶜ ∩ (Ioo a b ∩ Ioo (0:ℝ) 1)) :=
    hS.isClosed.isOpen_compl.inter (isOpen_Ioo.inter isOpen_Ioo)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ⟨hyS,hyJ⟩)
  obtain ⟨q,hql,hqr⟩ := exists_rat_btwn (show y-δ < y+δ by linarith)
  have hq : (q:ℝ) ∈ Sᶜ ∩ (Ioo a b ∩ Ioo (0:ℝ) 1) := by
    apply hd
    rw [Metric.mem_ball, Real.dist_eq,abs_lt]
    exact ⟨by linarith,by linarith⟩
  have hneq : x ≠ (q:ℝ) := fun he => hq.1 (he ▸ hx.1)
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · obtain ⟨l,hl⟩ := (hS.inter_right isClosed_Iic).exists_isGreatest
      ⟨x,hx.1,hlt.le⟩
    exact ⟨q,l,hq.2.2,hq.1,⟨ha.trans_le (hl.2 ⟨hx.1,hlt.le⟩),
      hl.1.2.trans_lt hq.2.1.2⟩,Or.inl hl⟩
  · obtain ⟨l,hl⟩ := (hS.inter_right isClosed_Ici).exists_isLeast
      ⟨x,hx.1,hgt.le⟩
    exact ⟨q,l,hq.2.2,hq.1,⟨hq.2.1.1.trans_le hl.1.2,
      (hl.2 ⟨hx.1,hgt.le⟩).trans_lt hb⟩,Or.inr hl⟩

end BrownianSpanGlobal
