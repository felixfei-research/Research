import SpanFixedCopy
open Set
namespace BrownianSpanGlobal

theorem lower_endpoint_rational_near {x ε : ℝ} (hx : 0≤x) (he : 0<ε) :
    ∃ p : ℚ, 0≤(p:ℝ) ∧ x-ε<(p:ℝ) ∧
      ((p:ℝ)<x ∨ ((p:ℝ)=0 ∧ x=0)) := by
  by_cases hx0 : x=0
  · exact ⟨0,by simp,by simp [hx0,he],Or.inr ⟨by simp,hx0⟩⟩
  · have hm : max 0 (x-ε) < x := max_lt (lt_of_le_of_ne hx (Ne.symm hx0)) (by linarith)
    obtain ⟨p,hpl,hpr⟩ := exists_rat_btwn hm
    exact ⟨p,(le_max_left _ _).trans hpl.le,(le_max_right _ _).trans_lt hpl,Or.inl hpr⟩

theorem upper_endpoint_rational_near {x ε : ℝ} (hx : x≤1) (he : 0<ε) :
    ∃ q : ℚ, (q:ℝ)≤1 ∧ (q:ℝ)<x+ε ∧ (x<(q:ℝ) ∨ ((q:ℝ)=1 ∧ x=1)) := by
  by_cases hx1 : x=1
  · exact ⟨1,by simp,by simp [hx1,he],Or.inr ⟨by simp,hx1⟩⟩
  · have hm : x < min 1 (x+ε) := lt_min (lt_of_le_of_ne hx hx1) (by linarith)
    obtain ⟨q,hql,hqr⟩ := exists_rat_btwn hm
    exact ⟨q,hqr.le.trans (min_le_left _ _),hqr.trans_le (min_le_right _ _),Or.inl hql⟩

theorem outer_rational_geometry {s t cut : ℝ} (hs : 0≤s) (ht : t≤1)
    (hl : 0<t-s) (hl1 : t-s<1) (hc : t-s<cut) :
    ∃ (p q H : ℚ) (V : Set (ℝ × ℝ)), 0≤(p:ℝ) ∧ (q:ℝ)≤1 ∧
      (H:ℝ)<((q:ℝ)-(p:ℝ))/2 ∧ (q:ℝ)-(p:ℝ)<cut ∧
      (q:ℝ)-(p:ℝ)-(t-s) ∈ Ioo 0 (H:ℝ) ∧ IsOpen V ∧ (s,t)∈V ∧
      ∀ z∈(Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ∩ V, z∈Icc (p:ℝ) q ×ˢ Icc (p:ℝ) q := by
  let ε := min (cut-(t-s)) (t-s)/8
  have he : 0<ε := div_pos (lt_min (sub_pos.mpr hc) hl) (by norm_num)
  obtain ⟨p,hp,hpn,hps⟩ := lower_endpoint_rational_near hs he
  obtain ⟨q,hq,hqn,htq⟩ := upper_endpoint_rational_near ht he
  have hpsl : (p:ℝ)≤s := hps.elim le_of_lt fun h=>by rw [h.1,h.2]
  have htql : t≤(q:ℝ) := htq.elim le_of_lt fun h=>by rw [h.1,h.2]
  have hwidth : t-s < (q:ℝ)-(p:ℝ) := by
    rcases hps with h|h
    · linarith
    rcases htq with h'|h'
    · linarith
    · exfalso; linarith [h.2,h'.2]
  have he1 : ε≤(cut-(t-s))/8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have he2 : ε≤(t-s)/8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  obtain ⟨H,hHl,hHr⟩ := exists_rat_btwn (show (q:ℝ)-(p:ℝ)-(t-s)<((q:ℝ)-(p:ℝ))/2 by linarith)
  let P := if (p:ℝ)=0 then -1 else (p:ℝ)
  let Q := if (q:ℝ)=1 then 2 else (q:ℝ)
  have hP : P<s := by
    by_cases h : (p:ℝ)=0
    · simpa [P,h] using (show -1<s by linarith)
    · simp [P,h]; exact hps.resolve_right (fun hh=>h hh.1)
  have hQ : t<Q := by
    by_cases h : (q:ℝ)=1
    · simpa [Q,h] using (show t<2 by linarith)
    · simp [Q,h]; exact htq.resolve_right (fun hh=>h hh.1)
  refine ⟨p,q,H,Ioo P Q ×ˢ Ioo P Q,hp,hq,hHr,by linarith,
    ⟨by linarith,hHl⟩,isOpen_Ioo.prod isOpen_Ioo,⟨⟨hP,by linarith⟩,⟨by linarith,hQ⟩⟩,?_⟩
  rintro ⟨x,y⟩ ⟨⟨hx0,hy0⟩,hx,hy⟩
  have low (z : ℝ) (hz : 0≤z) (hzP : P<z) : (p:ℝ)≤z := by
    by_cases h : (p:ℝ)=0
    · simpa [h] using hz
    · simpa [P,h] using hzP.le
  have high (z : ℝ) (hz : z≤1) (hzQ : z<Q) : z≤(q:ℝ) := by
    by_cases h : (q:ℝ)=1
    · simpa [h] using hz
    · simpa [Q,h] using hzQ.le
  exact ⟨⟨low _ hx0.1 hx.1,high _ hx0.2 hx.2⟩,⟨low _ hy0.1 hy.1,high _ hy0.2 hy.2⟩⟩

theorem inner_rational_geometry {s t cut : ℝ} (hs : 0<s) (ht : t<1)
    (hl : 0<t-s) (hc : cut<t-s) :
    ∃ (p q H : ℚ), s<(p:ℝ) ∧ (q:ℝ)<t ∧ (p:ℝ)<(q:ℝ) ∧
    cut<(q:ℝ)-(p:ℝ) ∧ (t-s-((q:ℝ)-(p:ℝ))) ∈ Ioo 0 (H:ℝ) ∧
    (H:ℝ)<(p:ℝ) ∧ (H:ℝ)<1-(q:ℝ) ∧
    (s,t) ∈ Ioo ((p:ℝ)-(H:ℝ)) p ×ˢ Ioo (q:ℝ) ((q:ℝ)+(H:ℝ)) := by
  let ε := min (min s (1-t)) (min (t-s) (t-s-cut))/8
  have h₁ : ε ≤ s/8 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have h₂ : ε ≤ (1-t)/8 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have h₃ : ε ≤ (t-s)/8 := div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have h₄ : ε ≤ (t-s-cut)/8 := div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have he : 0<ε := div_pos (lt_min (lt_min hs (by linarith)) (lt_min hl (by linarith))) (by norm_num)
  obtain ⟨p,hpl,hpr⟩ := exists_rat_btwn (show s<s+ε by linarith)
  obtain ⟨q,hql,hqr⟩ := exists_rat_btwn (show t-ε<t by linarith)
  obtain ⟨H,hHl,hHr⟩ := exists_rat_btwn (show t-s-((q:ℝ)-(p:ℝ)) < min (p:ℝ) (1-(q:ℝ)) by
    exact lt_min (by linarith) (by linarith))
  exact ⟨p,q,H,hpl,hqr,by linarith,by linarith,⟨by linarith,hHl⟩,
    hHr.trans_le (min_le_left _ _),hHr.trans_le (min_le_right _ _),
    ⟨⟨by linarith,hpl⟩,⟨hqr,by linarith⟩⟩⟩

end BrownianSpanGlobal
