import SpanTieStrip
import SpanAllWindows
open Set
namespace BrownianSpanGlobal

abbrev RationalBox := ℚ × ℚ
def box (I : RationalBox) : Set ℝ := Icc (I.1:ℝ) (I.2:ℝ)
def validBox (I : RationalBox) := 0≤(I.1:ℝ) ∧ (I.2:ℝ)≤1
def atBox (I : RationalBox) (x : ℝ) := TimeBoxAt (I.1:ℝ) (I.2:ℝ) x

theorem rational_box_near {x ε : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (he : 0<ε) :
    ∃ I : RationalBox, validBox I ∧ atBox I x ∧ x-ε<(I.1:ℝ) ∧ (I.2:ℝ)<x+ε := by
  obtain ⟨p,hp,hpn,hps⟩ := lower_endpoint_rational_near hx.1 he
  obtain ⟨q,hq,hqn,htq⟩ := upper_endpoint_rational_near hx.2 he
  have hpsl : (p:ℝ)≤x := hps.elim le_of_lt fun h=>by rw [h.1,h.2]
  have htql : x≤(q:ℝ) := htq.elim le_of_lt fun h=>by rw [h.1,h.2]
  refine ⟨(p,q),⟨hp,hq⟩,⟨hx,⟨hpsl,htql⟩,?_,?_⟩,hpn,hqn⟩
  · intro hx
    exact hps.resolve_right (fun h=>hx.ne' h.2)
  · intro hx
    exact htq.resolve_right (fun h=>hx.ne h.2)

structure TieBoxes where
  first : RationalBox
  laterEnd : RationalBox
  otherFirst : RationalBox
  otherEnd : RationalBox
  deriving DecidableEq, Countable

def TieBoxes.valid (I : TieBoxes) : Prop :=
  validBox I.first ∧ validBox I.laterEnd ∧ validBox I.otherFirst ∧ validBox I.otherEnd ∧
  (I.first.2:ℝ) < (I.laterEnd.1:ℝ) ∧
  (I.otherFirst.2:ℝ) < (I.laterEnd.1:ℝ) ∧
  (I.otherEnd.2:ℝ) < (I.laterEnd.1:ℝ)

def TieBoxes.atPairs (I : TieBoxes) (x y : ℝ × ℝ) :=
  atBox I.first x.1 ∧ atBox I.laterEnd x.2 ∧
  atBox I.otherFirst y.1 ∧ atBox I.otherEnd y.2

theorem choose_tie_boxes {x y : ℝ × ℝ}
    (hx : x∈Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
    (hlag : 0<lag x) (hylag : 0<lag y) (hlater : y.2<x.2) :
    ∃ I : TieBoxes, I.valid ∧ I.atPairs x y := by
  let ε := min (x.2-x.1) (min (x.2-y.1) (x.2-y.2))/4
  have hε : 0<ε := div_pos
    (lt_min hlag (lt_min (by change 0<y.2-y.1 at hylag; linarith) (by linarith))) (by norm_num)
  have h1 : ε≤(x.2-x.1)/4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have h2 : ε≤(x.2-y.1)/4 :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have h3 : ε≤(x.2-y.2)/4 :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  obtain ⟨I1,hI1,hi1,_,hIr⟩ := rational_box_near hx.1 hε
  obtain ⟨I2,hI2,hi2,hIl,_⟩ := rational_box_near hx.2 hε
  obtain ⟨J1,hJ1,hj1,_,hJr⟩ := rational_box_near hy.1 hε
  obtain ⟨J2,hJ2,hj2,_,hKr⟩ := rational_box_near hy.2 hε
  exact ⟨⟨I1,I2,J1,J2⟩,⟨hI1,hI2,hJ1,hJ2,by linarith,by linarith,by linarith⟩,
    hi1,hi2,hj1,hj2⟩

noncomputable def TieBoxes.rampStart (I : TieBoxes) : ℝ :=
  max I.first.2 (max I.otherFirst.2 I.otherEnd.2)

noncomputable def TieBoxes.ramp (I : TieBoxes) (t : ℝ) :=
  max 0 (min 1 ((t-I.rampStart)/((I.laterEnd.1:ℝ)-I.rampStart)))

lemma TieBoxes.ramp_positive_width {I : TieBoxes} (h : I.valid) :
    I.rampStart < (I.laterEnd.1:ℝ) := max_lt h.2.2.2.2.1 (max_lt h.2.2.2.2.2.1 h.2.2.2.2.2.2)

lemma TieBoxes.ramp_zero_of_le {I : TieBoxes} (h : I.valid) {t : ℝ} (ht : t≤I.rampStart) :
    I.ramp t=0 := by
  have hden := sub_pos.mpr (I.ramp_positive_width h)
  have hn := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hden.le
  unfold TieBoxes.ramp
  rw [min_eq_right (hn.trans (show (0:ℝ)≤1 by norm_num)),max_eq_left hn]

lemma TieBoxes.ramp_one_of_le {I : TieBoxes} (h : I.valid) {t : ℝ} (ht : (I.laterEnd.1:ℝ)≤t) :
    I.ramp t=1 := by
  have hden := sub_pos.mpr (I.ramp_positive_width h)
  have hn : 1≤(t-I.rampStart)/((I.laterEnd.1:ℝ)-I.rampStart) := (le_div_iff₀ hden).mpr (by linarith)
  simp [TieBoxes.ramp,min_eq_left hn]

lemma TieBoxes.ramp_on_boxes {I : TieBoxes} (h : I.valid) :
    (∀ t∈box I.first, I.ramp t=0) ∧ (∀ t∈box I.laterEnd, I.ramp t=1) ∧
    (∀ t∈box I.otherFirst, I.ramp t=0) ∧ (∀ t∈box I.otherEnd, I.ramp t=0) := by
  exact ⟨fun _ ht=> I.ramp_zero_of_le h (ht.2.trans (le_max_left _ _)),
    fun _ ht=> I.ramp_one_of_le h ht.1,
    fun _ ht=> I.ramp_zero_of_le h (ht.2.trans ((le_max_left _ _).trans (le_max_right _ _))),
    fun _ ht=> I.ramp_zero_of_le h (ht.2.trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

end BrownianSpanGlobal
