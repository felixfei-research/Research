import SpanFixedWindows
open Set
namespace BrownianSpanGlobal

theorem local_lag_exact {W : ℝ → ℝ} (hW : Continuous W)
    {cut : Set ℝ} (hc : IsClosed cut) {V C : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hVC : pairs W ∩ V ⊆ C) {l : ℝ} {p₀ : ℝ × ℝ} (hpV : p₀ ∈ V)
    (hu : ∀ p ∈ pairs W, lag p = l → p = p₀) :
    ∃ δ > 0, ∀ y ∈ cut, |y-l| < δ → (y ∈ spans W ↔ y ∈ lag '' (pairs W ∩ C)) := by
  obtain ⟨δ,hd,hm⟩ := near_cut_pairs_inside hW hc hV hpV hu
  refine ⟨δ,hd,?_⟩
  intro y hy hy'
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,⟨hp,hVC ⟨hp,hm p hp hy hy'⟩⟩,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp.1,rfl⟩

theorem greatest_cut_forward_actual {W : ℝ → ℝ} (hW : Continuous W)
    {cut l p q H : ℝ} {p₀ : ℝ × ℝ}
    (hp : 0 ≤ p) (hq : q ≤ 1) (hH : H ≤ q-p) (hcut : q-p ≤ cut)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hVC : pairs W ∩ V ⊆ Icc p q ×ˢ Icc p q)
    (hpV : p₀ ∈ V)
    (hu : ∀ t ∈ pairs W, lag t = l → t = p₀) :
    ∃ δ > 0, ∀ h ∈ Icc 0 H, |h-(q-p-l)| < δ →
      (q-p-h ∈ spans W ↔
        ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v=h ∧ forward W p q u v = W q-W p) := by
  obtain ⟨δ,hd,hm⟩ := local_lag_exact hW (isClosed_Iic (a:=cut)) hV hVC hpV hu
  refine ⟨δ,hd,?_⟩
  intro h hh hd'
  have hy : q-p-h ∈ Iic cut := by have := hh.1; change q-p-h≤cut; linarith
  have hd'' : |q-p-h-l| < δ := by
    rw [show q-p-h-l = -(h-(q-p-l)) by ring,abs_neg]; exact hd'
  exact (hm _ hy hd'').trans (forward_window_iff hp hq (hh.2.trans hH))

theorem least_cut_backward_actual {W : ℝ → ℝ} (hW : Continuous W)
    {cut l p q H : ℝ} {p₀ : ℝ × ℝ}
    (hp : 0 ≤ p-H) (hq : q+H ≤ 1) (hpq : p ≤ q) (hcut : cut ≤ q-p)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hVC : pairs W ∩ V ⊆ Icc (p-H) p ×ˢ Icc q (q+H)) (hpV : p₀ ∈ V)
    (hu : ∀ t ∈ pairs W, lag t = l → t = p₀) :
    ∃ δ > 0, ∀ h ∈ Icc 0 H, |h-(l-(q-p))| < δ →
      (q-p+h ∈ spans W ↔
        ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v=h ∧ backward W p q u v = W q-W p) := by
  obtain ⟨δ,hd,hm⟩ := local_lag_exact hW (isClosed_Ici (a:=cut)) hV hVC hpV hu
  refine ⟨δ,hd,?_⟩
  intro h hh hd'
  have hy : q-p+h ∈ Ici cut := by have := hh.1; change cut≤q-p+h; linarith
  have hd'' : |q-p+h-l| < δ := by
    rw [show q-p+h-l = h-(l-(q-p)) by ring]; exact hd'
  exact (hm _ hy hd'').trans (backward_window_iff hp hq hpq hh.1 hh.2)

end BrownianSpanGlobal
