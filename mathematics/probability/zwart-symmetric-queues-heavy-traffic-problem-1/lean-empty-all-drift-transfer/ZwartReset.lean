import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace ZwartEmpty

def SSCFailure (a epsilon horizon : ℝ) (W Q : ℝ→ℝ) : Prop :=
  ∃ t∈Icc 0 horizon,epsilon < |W t-a*Q t|

theorem failure_inside_long_horizon {e eps T T₀ τ : ℝ} {W Q : ℝ→ℝ}
    (hτ : 0≤τ) (hτ' : τ≤T₀)
    (h : SSCFailure e eps T (fun t=>W (τ+t)) (fun t=>Q (τ+t))) :
    SSCFailure e eps (T+T₀) W Q := by
  rcases h with ⟨t,ht,h⟩
  exact ⟨τ+t,⟨by linarith [ht.1],by linarith [ht.2]⟩,h⟩

noncomputable def reflectedWork (Y : ℝ→ℝ) (t : ℝ) : ℝ :=
  Y t-min 0 (sInf (Y '' Icc 0 t))

theorem reflected_work_at_first_downcrossing {Y : ℝ→ℝ} {T : ℝ} (hT : 0<T)
    (hY0 : 0≤Y 0) (hYT : Y T<0)
    (hRight : ∀ t∈Icc 0 T,ContinuousWithinAt Y (Ici t) t)
    (hNoDown : ∀ t∈Ioc 0 T,∃ y≤Y t,Tendsto Y (𝓝[<] t) (𝓝 y)) :
    ∃ τ∈Icc 0 T,reflectedWork Y τ=0 := by
  let S := {t∈Icc 0 T | Y t<0}
  have hST : T∈S := ⟨⟨hT.le,le_rfl⟩,hYT⟩
  have hB : BddBelow S := ⟨0,fun t ht=>ht.1.1⟩
  let τ := sInf S
  have ht0 : 0≤τ := le_csInf ⟨T,hST⟩ fun t ht=>ht.1.1
  have htT : τ≤T := csInf_le hB hST
  have hBefore (t : ℝ) (ht : 0≤t) (htt : t<τ) : 0≤Y t := by
    by_contra! H
    exact not_le_of_gt htt (csInf_le hB ⟨⟨ht,htt.le.trans htT⟩,H⟩)
  have htVal : Y τ≤0 := by
    by_contra! hp
    have hNh : ∀ᶠ u in 𝓝[≥] τ,0<Y u := (hRight τ ⟨ht0,htT⟩).tendsto (Ioi_mem_nhds hp)
    rcases (mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hNh) with ⟨U,hU,hsU⟩
    rcases Metric.mem_nhds_iff.mp hU with ⟨δ,hδ,hδU⟩
    obtain ⟨u,hu,huLt⟩ := exists_lt_of_csInf_lt ⟨T,hST⟩ (by change τ<τ+δ; linarith)
    have hτu : τ≤u := csInf_le hB hu
    have huDist : u∈Metric.ball τ δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hτu)]
      linarith
    exact (not_lt_of_ge (hsU ⟨hδU huDist,hτu⟩).le) hu.2
  have htNonneg : 0≤Y τ := by
    by_cases ht : τ=0
    · simpa [ht] using hY0
    · have htpos : 0<τ := lt_of_le_of_ne ht0 (Ne.symm ht)
      obtain ⟨y,hy,hY⟩ := hNoDown τ ⟨htpos,htT⟩
      have hev : ∀ᶠ t in 𝓝[<] τ,0≤Y t := by
        filter_upwards [self_mem_nhdsWithin (a:=τ) (s:=Iio τ),
          (nhdsWithin_le_nhds : 𝓝[<] τ≤𝓝 τ) (Ioi_mem_nhds htpos)] with t hlt hgt
        exact hBefore t hgt.le hlt
      exact (ge_of_tendsto hY hev).trans hy
  have hzero := le_antisymm htVal htNonneg
  have hnonneg (t : ℝ) (ht : t∈Icc 0 τ) : 0≤Y t := by
    rcases ht.2.lt_or_eq with h|rfl
    · exact hBefore t ht.1 h
    · exact htNonneg
  have hS : sInf (Y '' Icc 0 τ)=0 := by
    have h0 : 0∈Y '' Icc 0 τ := ⟨τ,⟨ht0,le_rfl⟩,hzero⟩
    have hh : ∀ y∈Y '' Icc 0 τ,0≤y := by
      rintro y ⟨t,ht,rfl⟩
      exact hnonneg _ ht
    exact le_antisymm (csInf_le ⟨0,hh⟩ h0) (le_csInf ⟨0,h0⟩ hh)
  exact ⟨τ,⟨ht0,htT⟩,by simp [reflectedWork,hzero,hS]⟩

theorem quantified_regeneration_transfer
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (stat : ℕ→Measure Ω₁) (empty : ℕ→Measure Ω₂)
    (W Q : ℕ→Ω₁→ℝ→ℝ) (W₀ Q₀ : ℕ→Ω₂→ℝ→ℝ)
    (τ : ℕ→Ω₁→ℝ) (T T₀ : ℕ→ℝ) (e : ℝ) (eps : ℕ→ℝ)
    (hMarkov : ∀ᶠ r in atTop,
      stat r {ω | τ r ω∈Icc 0 (T₀ r) ∧
        SSCFailure e (eps r) (T r) (fun t=>W r ω (τ r ω+t)) (fun t=>Q r ω (τ r ω+t))} =
      stat r {ω | τ r ω∈Icc 0 (T₀ r)}*empty r {ω | SSCFailure e (eps r) (T r) (W₀ r ω) (Q₀ r ω)})
    (hlaunch : ∃ p : ℝ≥0∞,0<p ∧ p<⊤ ∧ ∀ᶠ r in atTop,p≤stat r {ω | τ r ω∈Icc 0 (T₀ r)})
    (hStat : Tendsto (fun r=>stat r {ω | SSCFailure e (eps r) (T r+T₀ r) (W r ω) (Q r ω)}) atTop (𝓝 0)) :
    Tendsto (fun r=>empty r {ω | SSCFailure e (eps r) (T r) (W₀ r ω) (Q₀ r ω)}) atTop (𝓝 0) := by
  obtain ⟨p,hp,hpT,hL⟩ := hlaunch
  have hE : ∀ᶠ r in atTop, empty r {ω | SSCFailure e (eps r) (T r) (W₀ r ω) (Q₀ r ω)}
      ≤ p⁻¹ * stat r {ω | SSCFailure e (eps r) (T r+T₀ r) (W r ω) (Q r ω)} := by
    filter_upwards [hL,hMarkov] with r hr hMr
    have H₁ := measure_mono (μ:=stat r)
      (show {ω | τ r ω∈Icc 0 (T₀ r) ∧
        SSCFailure e (eps r) (T r) (fun t=>W r ω (τ r ω+t)) (fun t=>Q r ω (τ r ω+t))} ⊆
        {ω | SSCFailure e (eps r) (T r+T₀ r) (W r ω) (Q r ω)} from
        fun ω h=>failure_inside_long_horizon h.1.1 h.1.2 h.2)
    rw [hMr] at H₁
    have H₂ := (mul_le_mul_right' hr (empty r {ω | SSCFailure e (eps r) (T r) (W₀ r ω) (Q₀ r ω)})).trans H₁
    have H₃ := mul_le_mul_left' H₂ p⁻¹
    rwa [←mul_assoc,ENNReal.inv_mul_cancel hp.ne' hpT.ne,one_mul] at H₃
  have hU := ENNReal.Tendsto.const_mul hStat (a:=p⁻¹) (by simp [hp.ne'])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hU)
    (.of_forall fun _=>bot_le) hE

end ZwartEmpty
