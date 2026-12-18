import ThermalScalarSwitch

open Set Filter
open scoped Topology
namespace ThermalScalar
noncomputable section

def activeOutMean (ell k n : ℝ) := (k*ell)*n+(k-1)

theorem mixed_active_unique_thermal_mean {ell k p q : ℝ} (he : 0<ell) (hE : ell<1)
    (hk : 1<k) (hp : 1<p) (hpq : p<q) :
    ∃ n : ℝ, 0<n ∧ ∀ x≥0, x≠n →
      thermalSchatten q (activeOutMean ell k x)/thermalSchatten p x <
      thermalSchatten q (activeOutMean ell k n)/thermalSchatten p n := by
  obtain ⟨r,hr,_,hm⟩ := mixed_active_unique_base he hE hk hp hpq
  let n := baseMean r
  have hn : 0<n := div_pos hr.1 (sub_pos.mpr hr.2)
  have hnr : meanBase n=r := meanBase_baseMean ⟨hr.1.le,hr.2⟩
  have hp0 : 0<p := by linarith
  have hq0 := hp0.trans hpq
  refine ⟨n,hn,fun x hx hnx=>?_⟩
  have hxr : meanBase x≠r := by
    intro H
    apply hnx
    dsimp only [n]
    rw [← H,baseMean_meanBase hx]
  have hk0 : 0<k := by linarith
  have hpos (x : ℝ) (hx : 0≤x) : 0≤activeOutMean ell k x := by
    unfold activeOutMean
    exact add_nonneg (mul_nonneg (mul_nonneg hk0.le he.le) hx) (sub_nonneg.mpr hk.le)
  have heq (x : ℝ) (hx : 0≤x) :
      ampBase k (lossBase ell (meanBase x))=meanBase (activeOutMean ell k x) := by
    rw [lossBase_meanBase he hE.le hx,ampBase_meanBase hk (mul_nonneg he.le hx)]
    congr 1
    unfold activeOutMean
    ring
  have hb := hm (meanBase x) (meanBase_mem hx) hxr
  rw [← hnr, heq x hx,heq n hn.le,
    baseWeight_meanBase hp0 hx,baseWeight_meanBase hq0 (hpos x hx),
    baseWeight_meanBase hp0 hn.le,baseWeight_meanBase hq0 (hpos n hn.le)] at hb
  exact hb

theorem active_unique_thermal_mean_open {ell k p q : ℝ} (he : 0<ell) (hE : ell≤1)
    (hk : 1≤k) (ha : ell<1 ∨ 1<k) (hp : 1<p) (hpq : p<q) :
    ∃ n : ℝ, 0<n ∧ ∀ x≥0, x≠n →
      thermalSchatten q (activeOutMean ell k x)/thermalSchatten p x <
      thermalSchatten q (activeOutMean ell k n)/thermalSchatten p n := by
  rcases (lt_or_eq_of_le hE) with hl|hl <;> rcases (lt_or_eq_of_le hk) with hK|hK
  · exact mixed_active_unique_thermal_mean he hl hK hp hpq
  · subst k
    simpa [activeOutMean] using pure_loss_unique_thermal_mean he hl hp hpq
  · subst ell
    obtain ⟨n,hn,h⟩ := pure_amplifier_unique_thermal_mean hK hp hpq
    refine ⟨n,hn,fun x hx hxn=>?_⟩
    simpa [activeOutMean,sub_eq_add_neg,add_assoc] using h x hx hxn
  · subst ell; subst k; simp at ha

#print axioms active_unique_thermal_mean_open
end
end ThermalScalar
