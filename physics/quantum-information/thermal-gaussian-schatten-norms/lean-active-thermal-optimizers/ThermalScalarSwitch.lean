import ThermalScalarSwitchContinuity

open Set Filter
open scoped Topology
namespace ThermalScalar
noncomputable section

def lossOpt (ell p u : ℝ) : ℝ :=
  if h : 0<ell ∧ ell<1 ∧ 1<p ∧ p<u then
    (lossDiff_single_crossing h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else 1

def ampOpt (k u q : ℝ) : ℝ :=
  if h : 1<k ∧ 1<u ∧ u<q then
    (ampDrive_single_crossing h.1 h.2.1 h.2.2).choose
  else 1

theorem lossOpt_eq_one (ell p : ℝ) : lossOpt ell p p=1 := by simp [lossOpt]
theorem ampOpt_eq_one (k q : ℝ) : ampOpt k q q=1 := by simp [ampOpt]

theorem lossOpt_int {ell p u : ℝ} (he : 0<ell) (hE : ell<1) (hp : 1<p) (hpu : p<u) :
    lossOpt ell p u∈Ioo 0 1 ∧ lossDiff ell p u (lossOpt ell p u)=0 ∧
      (∀ x∈Ico 0 (lossOpt ell p u),0<lossDiff ell p u x) ∧
      (∀ x∈Ioo (lossOpt ell p u) 1,lossDiff ell p u x<0) := by
  unfold lossOpt
  rw [dif_pos ⟨he,hE,hp,hpu⟩]
  exact (lossDiff_single_crossing he hE hp hpu).choose_spec

theorem ampOpt_int {k u q : ℝ} (hk : 1<k) (hu : 1<u) (huq : u<q) :
    ampOpt k u q∈Ioo 0 1 ∧ ampDrive k u q (ampOpt k u q)=0 ∧
      (∀ x∈Ico 0 (ampOpt k u q),0<ampDrive k u q x) ∧
      (∀ x∈Ioo (ampOpt k u q) 1,ampDrive k u q x<0) := by
  unfold ampOpt
  rw [dif_pos ⟨hk,hu,huq⟩]
  exact (ampDrive_single_crossing hk hu huq).choose_spec

theorem lossOpt_crossing {ell p u : ℝ} (he : 0<ell) (hE : ell<1) (hp : 1<p) (hpu : p≤u) :
    Crossing (lossDiff ell p u) (lossOpt ell p u) := by
  rcases hpu.eq_or_lt with h|h
  · subst u
    rw [lossOpt_eq_one]
    exact endpoint_crossing (fun _ hx=>lossDiff_equal_positive he hE hp hx)
  · obtain ⟨hI,hZ,hL,hR⟩ := lossOpt_int he hE hp h
    exact strict_crossing hI hZ hL hR

theorem ampOpt_crossing {k u q : ℝ} (hk : 1<k) (hu : 1<u) (huq : u≤q) :
    Crossing (ampDrive k u q) (ampOpt k u q) := by
  rcases huq.eq_or_lt with h|h
  · subst q
    rw [ampOpt_eq_one]
    exact endpoint_crossing (fun _ hx=>ampDrive_equal_positive hk hu hx)
  · obtain ⟨hI,hZ,hL,hR⟩ := ampOpt_int hk hu h
    exact strict_crossing hI hZ hL hR

theorem lossOpt_continuousOn {ell p q : ℝ} (he : 0<ell) (hE : ell<1) (hp : 1<p) :
    ContinuousOn (lossOpt ell p) (Icc p q) := by
  apply crossing_selector_continuousOn (F:=fun u=>lossDiff ell p u)
    (fun u hu=>lossOpt_crossing he hE hp hu.1)
  intro x hx
  have hs := lossBase_pos he hE.le hx.1 hx.2.le
  have h : Continuous (fun u : ℝ=>(lossBase ell x)^(u-1)) :=
    (Real.continuous_const_rpow hs.ne').comp (continuous_id.sub continuous_const)
  exact ((continuous_const.add (continuous_const.mul h)).sub continuous_const).continuousOn

theorem ampOpt_continuousOn {k p q : ℝ} (hk : 1<k) (hp : 1<p) :
    ContinuousOn (fun u=>ampOpt k u q) (Icc p q) := by
  apply crossing_selector_continuousOn (F:=fun u=>ampDrive k u q)
    (fun u hu=>ampOpt_crossing hk (hp.trans_le hu.1) hu.2)
  intro x hx
  have h : Continuous (fun u : ℝ=>x^(u-1)) :=
    (Real.continuous_const_rpow hx.1.ne').comp (continuous_id.sub continuous_const)
  exact (continuous_const.sub (continuous_const.mul h)).continuousOn

theorem optimizers_match_at_switch {ell k p q : ℝ} (he : 0<ell) (hE : ell<1)
    (hk : 1<k) (hp : 1<p) (hpq : p<q) :
    ∃ u∈Ioo p q, lossBase ell (lossOpt ell p u)=ampOpt k u q := by
  let H (u : ℝ) := lossBase ell (lossOpt ell p u)-ampOpt k u q
  have hf : ContinuousOn H (Icc p q) :=
    ((lossBase_continuousOn he hE.le).comp (lossOpt_continuousOn he hE hp)
      (fun u hu=>⟨(lossOpt_crossing he hE hp hu.1).1.1.le,(lossOpt_crossing he hE hp hu.1).1.2⟩)).sub
    (ampOpt_continuousOn hk hp)
  have hLossOne : lossBase ell 1=1 := by
    have hD : lossDenom ell 1=ell := by simp [lossDenom]
    simp [lossBase,hD,he.ne']
  have hL : 0<H p := by
    change 0<lossBase ell (lossOpt ell p p)-ampOpt k p q
    rw [lossOpt_eq_one,hLossOne]
    exact sub_pos.mpr (ampOpt_int hk hp hpq).1.2
  have hU : H q<0 := by
    change lossBase ell (lossOpt ell p q)-ampOpt k q q<0
    rw [ampOpt_eq_one]
    exact sub_neg.mpr (lossBase_lt_one he hE.le (lossOpt_int he hE hp hpq).1.2)
  obtain ⟨u,hu,hz⟩ := intermediate_value_Icc' hpq.le hf
    (show (0:ℝ)∈Icc (H q) (H p) from ⟨hU.le,hL.le⟩)
  refine ⟨u,⟨lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_⟩,sub_eq_zero.mp hz⟩
  · intro h; rw [← h] at hz; exact hL.ne' hz
  · intro h; rw [h] at hz; exact hU.ne hz

theorem mixed_active_unique_base {ell k p q : ℝ} (he : 0<ell) (hE : ell<1)
    (hk : 1<k) (hp : 1<p) (hpq : p<q) :
    ∃ r∈Ioo (0:ℝ) 1,
      (∃ u∈Ioo p q, r=lossOpt ell p u ∧ lossBase ell r=ampOpt k u q) ∧
      ∀ x∈Ico 0 1, x≠r →
      baseWeight q (ampBase k (lossBase ell x))/baseWeight p x <
      baseWeight q (ampBase k (lossBase ell r))/baseWeight p r := by
  obtain ⟨u,hu,hm⟩ := optimizers_match_at_switch he hE hk hp hpq
  have hU := hp.trans hu.1
  have hp0 : 0<p := by linarith
  have hu0 : 0<u := hp0.trans hu.1
  have hq0 : 0<q := hu0.trans hu.2
  obtain ⟨r,hr,hz,hL⟩ := loss_ratio_unique_base he hE hp hu.1
  obtain ⟨s,hs,hsz,hA⟩ := amp_ratio_unique_base hk hU hu.2
  have hOpt_r := lossOpt_crossing he hE hp hu.1.le
  have hOpt_s := ampOpt_crossing hk hU hu.2.le
  have hrE : r=lossOpt ell p u := by
    obtain ⟨hI,hZ,hL,hR⟩ := lossOpt_int he hE hp hu.1
    rcases lt_trichotomy r (lossOpt ell p u) with h|h|h
    · exact False.elim (((hOpt_r.2 r hr).1.mpr h).ne' hz)
    · exact h
    · exact False.elim (((hOpt_r.2 r hr).2.mpr h).ne hz)
  have hsE : s=ampOpt k u q := by
    rcases lt_trichotomy s (ampOpt k u q) with h|h|h
    · exact False.elim (((hOpt_s.2 s hs).1.mpr h).ne' hsz)
    · exact h
    · exact False.elim (((hOpt_s.2 s hs).2.mpr h).ne hsz)
  have hsR : lossBase ell r=s := by rw [hrE,hsE,hm]
  have hB (x : ℝ) (hx : x∈Ico 0 1) : lossBase ell x∈Ico 0 1 :=
    ⟨(lossBase_mem he hE.le ⟨hx.1,hx.2.le⟩).1,lossBase_lt_one he hE.le hx.2⟩
  have hApos (x : ℝ) (hx : x∈Ico 0 1) : 0<baseWeight q (ampBase k x) :=
    baseWeight_pos hq0 ⟨(ampBase_mem hk hx).1.le,(ampBase_mem hk hx).2⟩
  refine ⟨r,hr,⟨u,hu,hrE,hsR.trans hsE⟩,fun x hx hxr=>?_⟩
  have hrI : r∈Ico (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
  have hxs := hB x hx
  have hrS := hB r hrI
  have hLx := hL x hx hxr
  have hAx : baseWeight q (ampBase k (lossBase ell x))/baseWeight u (lossBase ell x) ≤
      baseWeight q (ampBase k (lossBase ell r))/baseWeight u (lossBase ell r) := by
    rw [hsR]
    by_cases h : lossBase ell x=s
    · rw [h]
    · exact (hA (lossBase ell x) hxs h).le
  have hprod := mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hLx hAx
    (div_pos (hApos _ hxs) (baseWeight_pos hu0 hxs))
    (div_nonneg (baseWeight_pos hu0 hrS).le (baseWeight_pos hp0 hrI).le)
  have hcancel (x : ℝ) (hx : x∈Ico 0 1) :
      baseWeight u (lossBase ell x)/baseWeight p x *
      (baseWeight q (ampBase k (lossBase ell x))/baseWeight u (lossBase ell x)) =
      baseWeight q (ampBase k (lossBase ell x))/baseWeight p x := by
    field_simp [(baseWeight_pos hu0 (hB x hx)).ne',(baseWeight_pos hp0 hx).ne']
  simpa only [hcancel x hx,hcancel r hrI] using hprod

#print axioms mixed_active_unique_base
end
end ThermalScalar
