import SpanCutWindows
open Set
namespace BrownianSpanGlobal

def ReverseEndpointOsc (W : ℝ → ℝ) : Prop :=
  ∀ p q : ℚ, 0<(p:ℝ) → (p:ℝ)<(q:ℝ) → (q:ℝ)<1 →
    W p ≠ W q ∧
    ∀ σ : ℝ, σ=1 ∨ σ= -1 →
      (∃ u ∈ Ico (0:ℝ) p, σ*(W ((p:ℝ)-u)-W p)>σ*(W 0-W p)) ∧
      (∃ v ∈ Ico (0:ℝ) (1-(q:ℝ)), σ*(W q-W ((q:ℝ)+v))>σ*(W q-W 1))

lemma span_of_backward_hit {W : ℝ → ℝ} {p q u v : ℝ}
    (hu : u∈Icc 0 p) (hv : v∈Icc 0 (1-q)) (hpq : p≤q)
    (h : backward W p q u v=W q-W p) :
    q-p+u+v ∈ spans W := by
  have hs0 : p-u ∈ Icc (0:ℝ) 1 := ⟨by linarith [hu.2],by linarith [hu.1,hv.1,hv.2]⟩
  have ht0 : q+v ∈ Icc (0:ℝ) 1 := ⟨by linarith [hu.1,hu.2,hv.1],by linarith [hv.2]⟩
  have hor : p-u≤q+v := by linarith [hu.1,hv.1]
  have he : W (p-u)=W (q+v) := by unfold backward at h; linarith
  exact ⟨(p-u,q+v),⟨⟨⟨hs0,ht0⟩,hor⟩,he⟩,by unfold lag; dsimp; ring⟩

lemma shorter_backward_hit {W : ℝ → ℝ} (hW : Continuous W)
    {p q u v σ : ℝ} (hu : u∈Icc 0 p) (hv : v∈Icc 0 (1-q)) (hpq : p≤q)
    (hs : σ ≠ 0) (hC : 0<σ*(W q-W p))
    (hHigh : σ*(W q-W p) < σ*backward W p q u v) :
    ∃ l ∈ spans W, q-p≤l ∧ l≤q-p+u+v := by
  let g := fun k : ℝ => σ*backward W p q (k*u) (k*v)
  have hg : Continuous g := by unfold g backward; fun_prop
  have h0 : g 0=0 := by unfold g backward; simp
  have h1 : g 1=σ*backward W p q u v := by unfold g; simp
  have hin : σ*(W q-W p) ∈ Icc (g 0) (g 1) := ⟨by rw [h0]; exact hC.le,by rw [h1]; exact hHigh.le⟩
  have hi := (convex_Icc (0:ℝ) 1).isPreconnected.intermediate_value
    (show (0:ℝ)∈Icc 0 1 by simp) (show (1:ℝ)∈Icc 0 1 by simp) hg.continuousOn hin
  obtain ⟨k,hk,hgk⟩ := hi
  have hku : k*u ∈ Icc 0 p :=
    ⟨mul_nonneg hk.1 hu.1,(mul_le_of_le_one_left hu.1 hk.2).trans hu.2⟩
  have hkv : k*v ∈ Icc 0 (1-q) :=
    ⟨mul_nonneg hk.1 hv.1,(mul_le_of_le_one_left hv.1 hk.2).trans hv.2⟩
  change σ*backward W p q (k*u) (k*v)=σ*(W q-W p) at hgk
  exact ⟨_,span_of_backward_hit hku hkv hpq (mul_left_cancel₀ hs hgk),
    by linarith [hku.1,hkv.1],by linarith [mul_le_of_le_one_left hu.1 hk.2,mul_le_of_le_one_left hv.1 hk.2]⟩

theorem least_cut_pair_is_interior {W : ℝ → ℝ} (hW : Continuous W)
    (hOsc : ReverseEndpointOsc W) {l cut : ℝ} (hcut : 0<cut) (hGap : cut ∉ spans W)
    (hMin : IsLeast (spans W ∩ Ici cut) l)
    {z : ℝ × ℝ} (hz : z∈pairs W) (hlz : lag z=l) :
    0<z.1 ∧ z.2<1 := by
  change z.2-z.1=l at hlz
  have hlc : cut<l := lt_of_le_of_ne hMin.1.2 (fun h=>hGap (h.symm ▸ hMin.1.1))
  have hz0 := hz.1.1.1.1
  have hz1 := hz.1.1.2.2
  obtain ⟨p,hp,hpr⟩ := exists_rat_btwn (show z.1<z.2-cut by linarith)
  obtain ⟨q,hql,hq⟩ := exists_rat_btwn (show (p:ℝ)+cut<z.2 by linarith)
  have hp0 : 0<(p:ℝ) := hz0.trans_lt hp
  have hq1 : (q:ℝ)<1 := hq.trans_le hz1
  have hpq : (p:ℝ)<(q:ℝ) := by linarith
  obtain ⟨hC,hEnds⟩ := hOsc p q hp0 hpq hq1
  have hσ : ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧ σ≠0 ∧ 0<σ*(W q-W p) := by
    rcases lt_or_gt_of_ne hC with h|h
    · exact ⟨1,Or.inl rfl,one_ne_zero,by linarith⟩
    · exact ⟨-1,Or.inr rfl,by norm_num,by linarith⟩
  obtain ⟨σ,hσ,hσ0,hσC⟩ := hσ
  have hcontra (u v : ℝ) (hu : u∈Icc 0 (p:ℝ)) (hv : v∈Icc 0 (1-(q:ℝ)))
      (hV : (q:ℝ)-(p:ℝ)+u+v<l)
      (hG : σ*(W q-W p)<σ*backward W p q u v) : False := by
    obtain ⟨k,hk,hkL,hkR⟩ := shorter_backward_hit hW hu hv hpq.le hσ0 hσC hG
    have hh : l≤k := hMin.2 ⟨hk,by change cut≤k; linarith⟩
    linarith
  have heq : W z.1=W z.2 := hz.2
  constructor
  · by_contra! hs
    have hs0 : z.1=0 := le_antisymm hs hz0
    obtain ⟨u,hu,hHigh⟩ := (hEnds σ hσ).1
    let v := z.2-(q:ℝ)
    apply hcontra u v ⟨hu.1,hu.2.le⟩ ⟨by dsimp [v]; linarith,by dsimp [v]; linarith⟩
    · dsimp [v]; linarith [hu.2]
    · unfold backward
      rw [show (q:ℝ)+v=z.2 by dsimp [v]; ring,←heq,hs0]
      nlinarith only [hHigh]
  · by_contra! ht
    have ht1 : z.2=1 := le_antisymm hz1 ht
    obtain ⟨v,hv,hHigh⟩ := (hEnds σ hσ).2
    let u := (p:ℝ)-z.1
    apply hcontra u v ⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩ ⟨hv.1,hv.2.le⟩
    · dsimp [u]; linarith [hv.2]
    · unfold backward
      rw [show (p:ℝ)-u=z.1 by dsimp [u]; ring,heq,ht1]
      nlinarith only [hHigh]

end BrownianSpanGlobal
