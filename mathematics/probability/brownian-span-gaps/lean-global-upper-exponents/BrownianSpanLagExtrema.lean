import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic
open Set Filter Topology
namespace BrownianSpan
def timeUnit : Set ℝ := Icc 0 1
abbrev Lag := ↥timeUnit
def startRange (h : Lag) : Set ℝ := Icc 0 (1-(h:ℝ))
def lagSamples (W : ℝ→ℝ) (h : Lag) : Set ℝ :=
  (fun s => W (s+(h:ℝ))-W s) '' startRange h
noncomputable def upperInc (W : ℝ→ℝ) (h : Lag) : ℝ := sSup (lagSamples W h)
noncomputable def lowerInc (W : ℝ→ℝ) (h : Lag) : ℝ := sInf (lagSamples W h)
def spanSet (W : ℝ→ℝ) : Set Lag := {h | 0∈lagSamples W h}

theorem lagSamples_compact {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit) (h : Lag) :
    IsCompact (lagSamples W h) := by
  apply isCompact_Icc.image_of_continuousOn
  have h₀ : ContinuousOn W (startRange h) := hW.mono (by
    intro x hx
    exact ⟨hx.1, (hx.2 : x≤1-(h:ℝ)).trans (by linarith [h.property.1])⟩)
  have h₁ : ContinuousOn (fun x => W (x+(h:ℝ))) (startRange h) := by
    apply hW.comp (continuous_id.add continuous_const).continuousOn
    intro x hx
    change x+(h:ℝ) ∈ timeUnit
    exact ⟨by linarith [hx.1,h.property.1],by linarith [hx.2]⟩
  exact h₁.sub h₀

theorem lagSamples_nonempty (W : ℝ→ℝ) (h : Lag) : (lagSamples W h).Nonempty :=
  ⟨W (0+(h:ℝ))-W 0,0,⟨le_rfl,by linarith [h.property.2]⟩,rfl⟩

theorem lag_clip_geometry (h k : Lag) {s : ℝ} (hs : s ∈ startRange h) :
    let t := min s (1-(k:ℝ))
    t ∈ startRange k ∧ |t-s|≤|(k:ℝ)-h| ∧
      |(t+(k:ℝ))-(s+(h:ℝ))|≤|(k:ℝ)-h| ∧
      s ∈ timeUnit ∧ s+(h:ℝ) ∈ timeUnit ∧ t ∈ timeUnit ∧ t+(k:ℝ) ∈ timeUnit := by
  let t := min s (1-(k:ℝ))
  have ht0 : 0≤t := le_min hs.1 (by linarith [k.property.2])
  have hts : t≤1-(k:ℝ) := min_le_right _ _
  have hmem : t ∈ startRange k := ⟨ht0,hts⟩
  have h₁ : |t-s|≤|(k:ℝ)-h| ∧ |(t+(k:ℝ))-(s+(h:ℝ))|≤|(k:ℝ)-h| := by
    by_cases ht : s≤1-(k:ℝ)
    · simp [t,min_eq_left ht,show s+(k:ℝ)-(s+(h:ℝ))=(k:ℝ)-h by ring]
    · have h' : 1-(k:ℝ)≤s := le_of_not_ge ht
      have hk : (h:ℝ)≤k := by linarith [hs.2]
      dsimp [t]
      rw [min_eq_right h',abs_of_nonneg (sub_nonneg.mpr hk),abs_of_nonpos (sub_nonpos.mpr h')]
      have hs' : s+(h:ℝ)≤1 := by linarith [hs.2]
      rw [abs_of_nonneg (show 0≤(1-(k:ℝ)+k)-(s+(h:ℝ)) by linarith)]
      constructor <;> linarith [hs.2]
  have hsT : s ∈ timeUnit := ⟨hs.1,by linarith [hs.2,h.property.1]⟩
  have hsT' : s+(h:ℝ) ∈ timeUnit := ⟨by linarith [hs.1,h.property.1],by linarith [hs.2]⟩
  have htT : t ∈ timeUnit := ⟨ht0,by linarith [hts,k.property.1]⟩
  have htT' : t+(k:ℝ) ∈ timeUnit := ⟨by linarith [k.property.1],by linarith⟩
  exact ⟨hmem,h₁.1,h₁.2,hsT,hsT',htT,htT'⟩

def modulusAt (W : ℝ→ℝ) (r ω : ℝ) : Prop :=
  ∀ s ∈ timeUnit, ∀ t ∈ timeUnit, |s-t|≤r → |W s-W t|≤ω

theorem upper_lag_increment_modulus {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit)
    {r ω : ℝ} (hmod : modulusAt W r ω) (h k : Lag) (hr : |(k:ℝ)-h|≤r) :
    upperInc W h≤upperInc W k+2*ω := by
  unfold upperInc
  refine csSup_le (lagSamples_nonempty W h) ?_
  rintro x ⟨s,hs,rfl⟩
  obtain ⟨ht,hts,htt,hsT,hsT',htT,htT'⟩ := lag_clip_geometry h k hs
  let t := min s (1-(k:ℝ))
  have hW0 := hmod t htT s hsT (hts.trans hr)
  have hW1 := hmod (t+(k:ℝ)) htT' (s+(h:ℝ)) hsT' (htt.trans hr)
  have hsup : W (t+(k:ℝ))-W t ≤ sSup (lagSamples W k) :=
    le_csSup (lagSamples_compact hW k).bddAbove ⟨t,ht,rfl⟩
  linarith [(abs_le.mp hW0).2,(abs_le.mp hW1).1]

theorem lower_lag_increment_modulus {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit)
    {r ω : ℝ} (hmod : modulusAt W r ω) (h k : Lag) (hr : |(k:ℝ)-h|≤r) :
    lowerInc W k-2*ω≤lowerInc W h := by
  unfold lowerInc
  refine le_csInf (lagSamples_nonempty W h) ?_
  rintro x ⟨s,hs,rfl⟩
  obtain ⟨ht,hts,htt,hsT,hsT',htT,htT'⟩ := lag_clip_geometry h k hs
  let t := min s (1-(k:ℝ))
  have hW0 := hmod t htT s hsT (hts.trans hr)
  have hW1 := hmod (t+(k:ℝ)) htT' (s+(h:ℝ)) hsT' (htt.trans hr)
  have hinf : sInf (lagSamples W k) ≤ W (t+(k:ℝ))-W t :=
    csInf_le (lagSamples_compact hW k).bddBelow ⟨t,ht,rfl⟩
  linarith [(abs_le.mp hW0).1,(abs_le.mp hW1).2]

theorem lag_extrema_modulus {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit)
    {r ω : ℝ} (hmod : modulusAt W r ω) (h k : Lag) (hr : |(k:ℝ)-h|≤r) :
    |upperInc W h-upperInc W k|≤2*ω ∧ |lowerInc W h-lowerInc W k|≤2*ω := by
  have hr' : |(h:ℝ)-k|≤r := by simpa [abs_sub_comm] using hr
  rw [abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
    [upper_lag_increment_modulus hW hmod h k hr,upper_lag_increment_modulus hW hmod k h hr',
     lower_lag_increment_modulus hW hmod h k hr,lower_lag_increment_modulus hW hmod k h hr']
end BrownianSpan
