import SpanWindowLocalization
open Set
namespace BrownianSpanGlobal

def forward (W : ℝ → ℝ) (p q u v : ℝ) : ℝ :=
  (W (p+u)-W p)+(W q-W (q-v))

def backward (W : ℝ → ℝ) (p q u v : ℝ) : ℝ :=
  (W (p-u)-W p)+(W q-W (q+v))

def belowLocal (W : ℝ → ℝ) (p q : ℝ) :=
  lag '' (pairs W ∩ (Icc p q ×ˢ Icc p q))

def aboveLocal (W : ℝ → ℝ) (p q H : ℝ) :=
  lag '' (pairs W ∩ (Icc (p-H) p ×ˢ Icc q (q+H)))

theorem forward_window_iff {W : ℝ → ℝ} {p q h : ℝ}
    (hp : 0 ≤ p) (hq : q ≤ 1) (hqph : h ≤ q-p) :
    q-p-h ∈ belowLocal W p q ↔
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v=h ∧ forward W p q u v = W q-W p := by
  constructor
  · rintro ⟨⟨s,t⟩,⟨⟨_, heq⟩,hs,ht⟩,hl⟩
    change W s = W t at heq
    change t-s=q-p-h at hl
    refine ⟨s-p,q-t,sub_nonneg.mpr hs.1,sub_nonneg.mpr ht.2,by linarith,?_⟩
    unfold forward
    rw [show p+(s-p)=s by ring,show q-(q-t)=t by ring,heq]
    ring
  · rintro ⟨u,v,hu,hv,huv,hf⟩
    have hs : p+u ∈ Icc p q := ⟨by linarith,by linarith⟩
    have ht : q-v ∈ Icc p q := ⟨by linarith,by linarith⟩
    unfold forward at hf
    have hy1 : p+u ∈ Icc (0:ℝ) 1 := ⟨hp.trans hs.1,hs.2.trans hq⟩
    have hy2 : q-v ∈ Icc (0:ℝ) 1 := ⟨hp.trans ht.1,ht.2.trans hq⟩
    have hor : p+u ≤ q-v := by linarith
    have heq : W (p+u)=W (q-v) := by linarith
    have hpairs : (p+u,q-v) ∈ pairs W := ⟨⟨⟨hy1,hy2⟩,hor⟩,heq⟩
    refine ⟨(p+u,q-v),⟨hpairs,hs,ht⟩,?_⟩
    unfold lag
    dsimp
    linarith

theorem backward_window_iff {W : ℝ → ℝ} {p q h H : ℝ}
    (hp : 0 ≤ p-H) (hq : q+H ≤ 1) (hpq : p ≤ q)
    (hh : 0 ≤ h) (hhH : h ≤ H) :
    q-p+h ∈ aboveLocal W p q H ↔
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v=h ∧ backward W p q u v = W q-W p := by
  constructor
  · rintro ⟨⟨s,t⟩,⟨⟨_, heq⟩,hs,ht⟩,hl⟩
    change W s = W t at heq
    change t-s=q-p+h at hl
    refine ⟨p-s,t-q,sub_nonneg.mpr hs.2,sub_nonneg.mpr ht.1,by linarith,?_⟩
    unfold backward
    rw [show p-(p-s)=s by ring,show q+(t-q)=t by ring,heq]
    ring
  · rintro ⟨u,v,hu,hv,huv,hf⟩
    have hs : p-u ∈ Icc (p-H) p := ⟨by linarith, by linarith⟩
    have ht : q+v ∈ Icc q (q+H) := ⟨by linarith,by linarith⟩
    unfold backward at hf
    have hy1 : p-u ∈ Icc (0:ℝ) 1 := ⟨hp.trans hs.1,by linarith [hs.2]⟩
    have hy2 : q+v ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],ht.2.trans hq⟩
    have hor : p-u ≤ q+v := by linarith
    have heq : W (p-u)=W (q+v) := by linarith
    have hpairs : (p-u,q+v) ∈ pairs W := ⟨⟨⟨hy1,hy2⟩,hor⟩,heq⟩
    refine ⟨(p-u,q+v),⟨hpairs,hs,ht⟩,?_⟩
    unfold lag
    dsimp
    linarith

end BrownianSpanGlobal
