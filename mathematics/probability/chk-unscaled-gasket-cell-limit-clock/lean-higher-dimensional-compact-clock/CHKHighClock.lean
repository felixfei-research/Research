import CHKEquilibrium
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Topology.Order.MonotoneConvergence
open Filter Topology Asymptotics
open scoped ENNReal
namespace CHKClock

noncomputable def coneLimit (d : ℕ) : ℝ≥0∞ := ⨅ R : {r : ℝ // 0<r},coneCapacity d R.val

theorem coneCapacity_limit (d : ℕ) {r : ℝ} (hr : 0<r) :
    Tendsto (fun l : ℕ=>coneCapacity d (r*l)) atTop (𝓝 (coneLimit d)) := by
  have hm : Antitone (fun l : ℕ=>coneCapacity d (r*l)) := by
    intro a b hab
    exact cap_antitone (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) hr.le)
  have he : (⨅ l : ℕ,coneCapacity d (r*l))=coneLimit d := by
    apply le_antisymm
    · apply le_iInf
      intro R
      obtain ⟨n,hn⟩ := exists_nat_ge (R.val/r)
      have hR : R.val≤r*n := by
        have hh := (div_le_iff₀ hr).1 hn
        linarith
      exact (iInf_le (fun l : ℕ=>coneCapacity d (r*l)) n).trans
        (cap_antitone R.property.le hR)
    · apply le_iInf
      intro n
      have hrn : 0<r*((n+1:ℕ):ℝ) := by positivity
      exact (iInf_le (fun R : {a : ℝ // 0<a}=>coneCapacity d R.val) ⟨_,hrn⟩).trans
        (cap_antitone (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) hr.le))
  rw [←he]
  exact tendsto_atTop_iInf hm

theorem gasket_choose_limit {d : ℕ} (hd : 1≤d) :
    Tendsto (fun l : ℕ=>((d+l-1).choose d:ℝ)/(l:ℝ)^d)
      atTop (𝓝 (1/(d.factorial:ℝ))) := by
  let k : ℕ := d-1
  have h_idx (n : ℕ) : k+n=d+n-1 := by dsimp [k]; omega
  have hN : Tendsto (fun n : ℕ => k+n) atTop atTop := by
    simpa [Nat.add_comm] using (tendsto_add_atTop_nat k)
  have hEquiv : (fun n : ℕ=>((k+n).choose d:ℝ)) ~[atTop]
      (fun n : ℕ=>((k+n:ℕ):ℝ)^d/(d.factorial:ℝ)) :=
    (isEquivalent_choose d).comp_tendsto hN
  have hden : ∀ᶠ n : ℕ in atTop, (((k+n:ℕ):ℝ)^d/(d.factorial:ℝ))≠0 := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    positivity
  rw [isEquivalent_iff_tendsto_one hden] at hEquiv
  have hr : Tendsto (fun n : ℕ => ((k+n:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    have hi := tendsto_natCast_div_add_atTop (k:ℝ)
    have h' := hi.inv₀ (by norm_num : (1:ℝ)≠0)
    simpa only [Nat.cast_add,inv_div,add_comm,inv_one] using h'
  have hM := hEquiv.mul ((hr.pow d).const_mul ((d.factorial:ℝ)⁻¹))
  simp only [Function.comp_apply,one_pow,mul_one,one_mul] at hM
  have hEt : (fun l : ℕ=>((d+l-1).choose d:ℝ)/(l:ℝ)^d) =ᶠ[atTop]
    (fun l : ℕ=>(((k+l).choose d:ℝ)/(((k+l:ℕ):ℝ)^d/(d.factorial:ℝ))) *
      ((d.factorial:ℝ)⁻¹ * (((k+l:ℕ):ℝ)/(l:ℝ))^d)) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [h_idx n]
    have hkn : (0:ℝ)<((d+n-1:ℕ):ℝ) := by
      have hi : 0<d+n-1 := by omega
      exact_mod_cast hi
    have hf : (0:ℝ)<(d.factorial:ℝ) := by positivity
    have hnp : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    rw [div_pow]
    field_simp [hkn.ne',hf.ne',hnp.ne']
  simpa only [one_div] using hM.congr' hEt.symm

noncomputable def actualClock (d : ℕ) (ρ : ℕ→ℝ) (l : ℕ) : ℝ :=
  (l:ℝ)^2/(2*ρ l*((d+l-1).choose d:ℝ))

theorem original_clock_limit (d : ℕ) (hd : 3≤d) {r M : ℝ} (hr : 0<r)
    (hM : 0<M) (ρ q : ℕ→ℝ)
    (hρ : ∀ᶠ l in atTop, 0<ρ l ∧ ρ l≤M)
    (hq : Tendsto q atTop (𝓝 2))
    (hid : ∀ᶠ l : ℕ in atTop, coneCapacity d (r*l)=
      ENNReal.ofReal ((q l)/(2*ρ l/((d:ℝ)+1)))) :
    0<(coneLimit d).toReal ∧ coneLimit d≠⊤ ∧
      Tendsto ρ atTop (𝓝 (((d:ℝ)+1)/(coneLimit d).toReal)) ∧
      Tendsto (fun l => actualClock d ρ l/(l:ℝ)^(2-(d:ℝ)))
        atTop (𝓝 ((d.factorial:ℝ)*(coneLimit d).toReal/(2*((d:ℝ)+1)))) := by
  have hFinite : coneLimit d≠⊤ := by
    obtain ⟨n,h⟩ := (hid.and (eventually_ge_atTop (1:ℕ))).exists
    have hh : 0<r*(n:ℝ) := by
      have hn : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      exact mul_pos hr hn
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [←h.1]
    exact iInf_le (fun R : {a : ℝ // 0<a}=>coneCapacity d R.val) ⟨_,hh⟩
  have hC := (ENNReal.continuousAt_toReal hFinite).tendsto.comp (coneCapacity_limit d hr)
  have hq1 := hq.eventually_const_lt (by norm_num : (1:ℝ)<2)
  have hCevent : ∀ᶠ l : ℕ in atTop,(d+1:ℝ)/(2*M)≤(coneCapacity d (r*l)).toReal := by
    filter_upwards [hid,hρ,hq1] with l hl hR h1
    have hdp : 0<(d:ℝ)+1 := by positivity
    have hDiv : 0<2*ρ l/((d:ℝ)+1) := div_pos (mul_pos (by norm_num) hR.1) hdp
    rw [hl,ENNReal.toReal_ofReal (div_nonneg (by linarith) hDiv.le)]
    apply (le_div_iff₀ hDiv).2
    calc
      _ = ρ l/M := by field_simp
      _ ≤ 1 := (div_le_one hM).2 hR.2
      _ ≤ _ := h1.le
  have hc : 0<(coneLimit d).toReal :=
    (by positivity : 0<(d+1:ℝ)/(2*M)).trans_le
      (le_of_tendsto_of_tendsto tendsto_const_nhds hC hCevent)
  have hEq : ρ =ᶠ[atTop] (fun l : ℕ =>
      q l*((d:ℝ)+1)/(2*(coneCapacity d (r*l)).toReal)) := by
    filter_upwards [hid,hρ,hq1] with l hl hR h1
    have hq0 : 0<q l := by linarith
    rw [hl,ENNReal.toReal_ofReal (div_nonneg hq0.le (div_nonneg (by linarith [hR.1]) (by positivity)))]
    have hρ0 : ρ l≠0 := hR.1.ne'
    field_simp
  have hRL : Tendsto ρ atTop (𝓝 (((d:ℝ)+1)/(coneLimit d).toReal)) := by
    have hh := (hq.mul (tendsto_const_nhds (x:=(d:ℝ)+1))).div
      ((tendsto_const_nhds (x:=(2:ℝ))).mul hC) (by positivity)
    have he : 2*((d:ℝ)+1)/(2*(coneLimit d).toReal)=((d:ℝ)+1)/(coneLimit d).toReal := by ring
    simpa only [he] using hh.congr' hEq.symm
  refine ⟨hc,hFinite,hRL,?_⟩
  have hD := gasket_choose_limit (d:=d) (by omega)
  have hP : (0:ℝ)<d.factorial := by positivity
  have hnt : 2*(((d:ℝ)+1)/(coneLimit d).toReal)*(1/(d.factorial:ℝ))≠0 :=
    (by positivity : 0<2*(((d:ℝ)+1)/(coneLimit d).toReal)*(1/(d.factorial:ℝ))).ne'
  have hrat := (tendsto_const_nhds (x:=(1:ℝ))).div
    (((tendsto_const_nhds (x:=(2:ℝ))).mul hRL).mul hD) hnt
  have hEq2 : (fun l : ℕ=>actualClock d ρ l/(l:ℝ)^(2-(d:ℝ))) =ᶠ[atTop]
      fun l=>1/(2*ρ l*(((d+l-1).choose d:ℝ)/(l:ℝ)^d)) := by
    filter_upwards [eventually_ge_atTop (1:ℕ),hρ] with l hl hlρ
    have hL : 0<(l:ℝ) := by exact_mod_cast (show 0<l by omega)
    have hCh : (0:ℝ)<((d+l-1).choose d:ℝ) := by
      exact_mod_cast Nat.choose_pos (show d≤d+l-1 by omega)
    have he : (l:ℝ)^(2-(d:ℝ))=(l:ℝ)^2/(l:ℝ)^d := by
      rw [Real.rpow_sub hL,Real.rpow_two,Real.rpow_natCast]
    rw [actualClock,he]
    field_simp [hL.ne',hCh.ne',hlρ.1.ne']
  have he : 1/(2*(((d:ℝ)+1)/(coneLimit d).toReal)*(1/(d.factorial:ℝ))) =
      (d.factorial:ℝ)*(coneLimit d).toReal/(2*((d:ℝ)+1)) := by field_simp
  simpa only [he] using hrat.congr' hEq2.symm

end CHKClock
