import SpanRationalGeometry
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace BrownianSpanGlobal
open BrownianSpan

def ForwardFamily (W : ℝ → ℝ) : Prop :=
  ∀ (p q H : ℚ), 0≤(p:ℝ) → (q:ℝ)≤1 → (H:ℝ)<((q:ℝ)-(p:ℝ))/2 →
    SuppliesFixedCopies (forward W p q) (W q-W p) H

def ReverseFamily (W : ℝ → ℝ) : Prop :=
  ∀ (p q H : ℚ), 0<(p:ℝ) → (p:ℝ)<(q:ℝ) → (q:ℝ)<1 →
    (H:ℝ)<(p:ℝ) → (H:ℝ)<1-(q:ℝ) →
    SuppliesFixedCopies (backward W p q) (W q-W p) H

def windowRadius (a b l : ℝ) := min (min (l-a) (b-l)) (min l (1-l))

theorem range_near_cut {l a b h T sign t₀ δ : ℝ}
    (hSign : sign=1 ∨ sign= -1) (hEq : sign*T+t₀=l)
    (hd : δ ≤ windowRadius a b l) (ht : |h-T|<δ) :
    sign*h+t₀ ∈ Ioo a b ∩ timeUnit := by
  have h0 : |sign*h+t₀-l| = |h-T| := by
    rw [←hEq,show sign*h+t₀-(sign*T+t₀)=sign*(h-T) by ring,abs_mul]
    rcases hSign with h|h <;> simp [h]
  have hm₁ := hd.trans ((min_le_left _ _).trans (min_le_left (l-a) (b-l)))
  have hm₂ := hd.trans ((min_le_left _ _).trans (min_le_right (l-a) (b-l)))
  have hm₃ := hd.trans ((min_le_right _ _).trans (min_le_left l (1-l)))
  have hm₄ := hd.trans ((min_le_right _ _).trans (min_le_right l (1-l)))
  have hs : |sign*h+t₀-l|<δ := by rwa [h0]
  rw [abs_lt] at hs
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem outer_extremizer_yields_actual_copy {W : ℝ → ℝ} (hW : Continuous W)
    (hFamily : ForwardFamily W) {l a b cut : ℝ} (hJ : l ∈ Ioo a b)
    (hl : l ∈ Ioo (0:ℝ) 1) (hcut : cut ∉ spans W)
    (hMax : IsGreatest (spans W ∩ Iic cut) l)
    {z : ℝ × ℝ} (hz : z ∈ pairs W) (hlz : lag z=l)
    (huniq : ∀ t ∈ pairs W, lag t=l → t=z) :
    statedLocalLower W a b := by
  change z.2-z.1=l at hlz
  have hlc : l<cut := lt_of_le_of_ne hMax.1.2 (fun h=>hcut (h ▸ hMax.1.1))
  have hz' : z ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := hz.1.1
  have hr : (0:ℝ) < windowRadius a b l :=
    lt_min (lt_min (sub_pos.mpr hJ.1) (sub_pos.mpr hJ.2)) (lt_min hl.1 (sub_pos.mpr hl.2))
  obtain ⟨p,q,H,V,hp,hq,hHH,hpc,hT,hopen,hzV,hVC⟩ :=
    outer_rational_geometry hz'.1.1 hz'.2.2 (show 0<z.2-z.1 by simpa [hlz] using hl.1)
      (show z.2-z.1<1 by simpa [hlz] using hl.2)
      (show z.2-z.1<cut by simpa [hlz] using hlc)
  have hTV : (q:ℝ)-(p:ℝ)-l ∈ Ioo 0 (H:ℝ) := by rwa [hlz] at hT
  have hHqp : (H:ℝ) ≤ (q:ℝ)-(p:ℝ) := by linarith [hTV.1,hTV.2,hl.1]
  have hfirst : IsLeast (Icc (0:ℝ) (H:ℝ) ∩ {h | levelHit (forward W p q) (W q-W p) h})
      ((q:ℝ)-(p:ℝ)-l) := by
    refine ⟨⟨⟨hTV.1.le,hTV.2.le⟩,?_⟩,?_⟩
    · apply (forward_window_iff (W:=W) hp hq (hTV.2.le.trans hHqp)).mp
      rw [show (q:ℝ)-(p:ℝ)-((q:ℝ)-(p:ℝ)-l)=l by ring]
      exact ⟨z,⟨hz,hVC z ⟨hz',hzV⟩⟩,hlz⟩
    · intro h hh
      have Hloc := (forward_window_iff (W:=W) hp hq (hh.1.2.trans hHqp)).mpr hh.2
      have Hg : (q:ℝ)-(p:ℝ)-h ∈ spans W := by
        rcases Hloc with ⟨y,hy,hyLag⟩
        exact ⟨y,hy.1,hyLag⟩
      have Hcmp := hMax.2 ⟨Hg,(sub_le_self _ hh.1.1).trans hpc.le⟩
      change (q:ℝ)-(p:ℝ)-h≤l at Hcmp
      change (q:ℝ)-(p:ℝ)-l≤h
      linarith
  obtain ⟨δ,hδ,hTrans⟩ := greatest_cut_forward_actual hW hp hq hHqp hpc.le hopen
    (fun z hz => hVC z ⟨hz.1.1.1,hz.2⟩) hzV huniq
  obtain ⟨D⟩ := hFamily p q H hp hq hHH _ hTV hfirst _ (lt_min hδ hr)
  apply transfer_actual_microscopic_copy (sign:= -1) (t₀:=(q:ℝ)-(p:ℝ)) hW (Or.inr rfl) D
  · intro h hh hd
    have he : (-1:ℝ)*h+((q:ℝ)-(p:ℝ))=(q:ℝ)-(p:ℝ)-h := by ring
    rw [he]
    exact hTrans h hh (hd.trans_le (min_le_left _ _))
  · exact fun h hh => range_near_cut (Or.inr rfl) (by ring) (min_le_right _ _) hh

theorem inner_extremizer_yields_actual_copy {W : ℝ → ℝ} (hW : Continuous W)
    (hFamily : ReverseFamily W) {l a b cut : ℝ} (hJ : l ∈ Ioo a b)
    (hl : l ∈ Ioo (0:ℝ) 1) (hcut : cut ∉ spans W)
    (hMin : IsLeast (spans W ∩ Ici cut) l)
    {z : ℝ × ℝ} (hz : z ∈ pairs W) (hlz : lag z=l) (hz0 : 0<z.1) (hz1 : z.2<1)
    (huniq : ∀ t ∈ pairs W, lag t=l → t=z) :
    statedLocalLower W a b := by
  change z.2-z.1=l at hlz
  have hlc : cut<l := lt_of_le_of_ne hMin.1.2 (fun h=>hcut (h.symm ▸ hMin.1.1))
  have hr : (0:ℝ) < windowRadius a b l :=
    lt_min (lt_min (sub_pos.mpr hJ.1) (sub_pos.mpr hJ.2)) (lt_min hl.1 (sub_pos.mpr hl.2))
  obtain ⟨p,q,H,hsp,hqt,hpq,hpc,hT,hHp,hHq,hzV⟩ :=
    inner_rational_geometry hz0 hz1
      (show 0<z.2-z.1 by simpa [hlz] using hl.1)
      (show cut<z.2-z.1 by simpa [hlz] using hlc)
  let V := Ioo ((p:ℝ)-(H:ℝ)) p ×ˢ Ioo (q:ℝ) ((q:ℝ)+(H:ℝ))
  have hp : 0≤(p:ℝ)-(H:ℝ) := by linarith
  have hq : (q:ℝ)+(H:ℝ)≤1 := by linarith
  have hTV : l-((q:ℝ)-(p:ℝ)) ∈ Ioo 0 (H:ℝ) := by rwa [hlz] at hT
  have hfirst : IsLeast (Icc (0:ℝ) (H:ℝ) ∩ {h | levelHit (backward W p q) (W q-W p) h})
      (l-((q:ℝ)-(p:ℝ))) := by
    refine ⟨⟨⟨hTV.1.le,hTV.2.le⟩,?_⟩,?_⟩
    · apply (backward_window_iff (W:=W) hp hq hpq.le hTV.1.le hTV.2.le).mp
      rw [show (q:ℝ)-(p:ℝ)+(l-((q:ℝ)-(p:ℝ)))=l by ring]
      exact ⟨z,⟨hz,Ioo_subset_Icc_self hzV.1,Ioo_subset_Icc_self hzV.2⟩,hlz⟩
    · intro h hh
      have Hloc := (backward_window_iff (W:=W) hp hq hpq.le hh.1.1 hh.1.2).mpr hh.2
      have Hg : (q:ℝ)-(p:ℝ)+h ∈ spans W := by
        rcases Hloc with ⟨y,hy,hyLag⟩
        exact ⟨y,hy.1,hyLag⟩
      have Hcmp := hMin.2 ⟨Hg,hpc.le.trans (le_add_of_nonneg_right hh.1.1)⟩
      change l≤(q:ℝ)-(p:ℝ)+h at Hcmp
      change l-((q:ℝ)-(p:ℝ))≤h
      linarith
  obtain ⟨δ,hδ,hTrans⟩ := least_cut_backward_actual hW hp hq hpq.le hpc.le
    (show IsOpen V from isOpen_Ioo.prod isOpen_Ioo)
    (fun _ hz=>⟨Ioo_subset_Icc_self hz.2.1,Ioo_subset_Icc_self hz.2.2⟩) hzV huniq
  obtain ⟨D⟩ := hFamily p q H (hz0.trans hsp) hpq (hqt.trans hz1)
    hHp hHq _ hTV hfirst _ (lt_min hδ hr)
  apply transfer_actual_microscopic_copy (sign:=1) (t₀:=(q:ℝ)-(p:ℝ)) hW (Or.inl rfl) D
  · intro h hh hd
    have he : (1:ℝ)*h+((q:ℝ)-(p:ℝ))=(q:ℝ)-(p:ℝ)+h := by ring
    rw [he]
    exact hTrans h hh (hd.trans_le (min_le_left _ _))
  · exact fun h hh => range_near_cut (Or.inl rfl) (by ring) (min_le_right _ _) hh

end BrownianSpanGlobal
