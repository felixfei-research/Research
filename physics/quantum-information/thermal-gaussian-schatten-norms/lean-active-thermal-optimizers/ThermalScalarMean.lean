import ThermalScalarRatio

open Set Filter
open scoped Topology
namespace ThermalScalar
noncomputable section

def meanBase (x : ℝ) := x/(1+x)
def baseMean (r : ℝ) := r/(1-r)
def thermalSchatten (p n : ℝ) := ((1+n)^p - n^p)^(-p⁻¹)

theorem meanBase_mem {n : ℝ} (hn : 0≤n) : meanBase n∈Ico 0 1 := by
  have H : 0<1+n := by linarith
  unfold meanBase
  exact ⟨div_nonneg hn H.le,(div_lt_iff₀ H).2 (by linarith)⟩

theorem baseMean_nonneg {r : ℝ} (hr : r∈Ico 0 1) : 0≤baseMean r :=
  div_nonneg hr.1 (sub_pos.mpr hr.2).le

theorem meanBase_baseMean {r : ℝ} (hr : r∈Ico 0 1) : meanBase (baseMean r)=r := by
  have h₁ : 1-r≠0 := sub_ne_zero.mpr hr.2.ne'
  have h₂ : 1+baseMean r≠0 := by linarith [baseMean_nonneg hr]
  unfold meanBase
  field_simp [h₂]
  unfold baseMean
  field_simp [h₁]
  ring

theorem baseMean_meanBase {n : ℝ} (hn : 0≤n) : baseMean (meanBase n)=n := by
  have h₁ : 1+n≠0 := by linarith
  have h₂ : 1-meanBase n≠0 := sub_ne_zero.mpr (meanBase_mem hn).2.ne'
  unfold baseMean
  field_simp [h₂]
  unfold meanBase
  field_simp [h₁]
  ring

theorem lossBase_meanBase {ell n : ℝ} (he : 0<ell) (hE : ell≤1) (hn : 0≤n) :
    lossBase ell (meanBase n)=meanBase (ell*n) := by
  have h := meanBase_mem hn
  have hd := (lossDenom_pos he hE h.2.le).ne'
  have hden : 1+n≠0 := by linarith
  have hden2 : 1+ell*n≠0 := by linarith [mul_nonneg he.le hn]
  have hD : lossDenom ell (meanBase n) = (1+ell*n)/(1+n) := by
    unfold lossDenom meanBase
    field_simp [hden] <;> ring
  rw [lossBase,hD]
  unfold meanBase
  field_simp [hden,hden2] <;> ring

theorem baseWeight_meanBase {p n : ℝ} (hp : 0<p) (hn : 0≤n) :
    baseWeight p (meanBase n)=thermalSchatten p n := by
  have hB : 0<1+n := by linarith
  have hdiff : 0<(1+n)^p-n^p := by
    apply sub_pos.mpr
    exact Real.rpow_lt_rpow hn (by linarith) hp
  have hrp : (meanBase n)^p=n^p/(1+n)^p := Real.div_rpow hn hB.le p
  have heq : 1-(meanBase n)^p = ((1+n)^p-n^p)/(1+n)^p := by
    rw [hrp]
    field_simp [(Real.rpow_pos_of_pos hB p).ne']
  have hlin : 1-meanBase n=1/(1+n) := by unfold meanBase; field_simp [hB.ne']; ring
  have hk : ((1+n)^p)^(p⁻¹)=1+n := by
    rw [← Real.rpow_mul hB.le,mul_inv_cancel₀ hp.ne',Real.rpow_one]
  unfold baseWeight thermalSchatten
  rw [heq,Real.div_rpow hdiff.le (Real.rpow_nonneg hB.le _),hk,hlin,Real.rpow_neg hdiff.le]
  field_simp [hB.ne',(Real.rpow_pos_of_pos hdiff _).ne']

theorem pure_loss_unique_thermal_mean {ell p q : ℝ} (he : 0<ell) (hE : ell<1)
    (hp : 1<p) (hpq : p<q) :
    ∃ n : ℝ, 0<n ∧ ∀ x≥0, x≠n →
      thermalSchatten q (ell*x)/thermalSchatten p x <
        thermalSchatten q (ell*n)/thermalSchatten p n := by
  obtain ⟨r,hr,_,hm⟩ := loss_ratio_unique_base he hE hp hpq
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
  have hb := hm (meanBase x) (meanBase_mem hx) hxr
  rw [← hnr,lossBase_meanBase he hE.le hx,lossBase_meanBase he hE.le hn.le,
    baseWeight_meanBase hp0 hx,baseWeight_meanBase hq0 (mul_nonneg he.le hx),
    baseWeight_meanBase hp0 hn.le,baseWeight_meanBase hq0 (mul_nonneg he.le hn.le)] at hb
  exact hb

#print axioms pure_loss_unique_thermal_mean
end
end ThermalScalar
