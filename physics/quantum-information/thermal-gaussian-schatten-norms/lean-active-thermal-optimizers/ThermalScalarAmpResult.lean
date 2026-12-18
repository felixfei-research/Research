import ThermalScalarAmpRoot

open Set Filter
open scoped Topology
namespace ThermalScalar
noncomputable section

def ampLogRatio (k p q r : ℝ) := baseLogWeight q (ampBase k r)-baseLogWeight p r

theorem ampBase_continuous (k : ℝ) : Continuous (ampBase k) := by
  exact continuous_const.sub ((continuous_const.sub continuous_id).div_const k)

theorem ampLogRatio_continuousOn {k p q : ℝ} (hk : 1<k) (hp : 0<p) (hq : 0<q) :
    ContinuousOn (ampLogRatio k p q) (Ico 0 1) := by
  exact ((baseLogWeight_continuousOn hq).comp (ampBase_continuous k).continuousOn
    (fun r hr=>⟨(ampBase_mem hk hr).1.le,(ampBase_mem hk hr).2⟩)).sub
      (baseLogWeight_continuousOn hp)

theorem ampLogRatio_deriv {k p q r : ℝ} (hk : 1<k)
    (hp : 0<p) (hq : 0<q) (hr : r∈Ioo 0 1) :
    deriv (ampLogRatio k p q) r =
      ampDrive k p q r/(k*(1-(ampBase k r)^q)*(1-r^p)) := by
  have hk0 : 0<k := by linarith
  let s := ampBase k r
  have hS : s∈Ioo (0:ℝ) 1 := ampBase_mem hk ⟨hr.1.le,hr.2⟩
  have h₁ : HasDerivAt (ampBase k) (1/k) r := by
    convert (hasDerivAt_const r (1:ℝ)).sub
      (((hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r)).div_const k) using 1
    ring
  have hin := hasDerivAt_baseLogWeight hp hr
  have hout := (hasDerivAt_baseLogWeight hq hS).comp r h₁
  change deriv (baseLogWeight q ∘ ampBase k-baseLogWeight p) r = _
  rw [(hout.sub hin).deriv]
  unfold baseThermalRate ampDrive
  have hS1 : 1-r=k*(1-s) := by unfold s ampBase; field_simp [hk0.ne']; ring
  have hsk : k*s=r+(k-1) := by unfold s ampBase; field_simp [hk0.ne']; ring
  have hR : 1-r^p≠0 := (one_sub_rpow_pos hp ⟨hr.1.le,hr.2⟩).ne'
  have hSq : 1-s^q≠0 := (one_sub_rpow_pos hq ⟨hS.1.le,hS.2⟩).ne'
  have hspos : 1-s≠0 := (sub_pos.mpr hS.2).ne'
  change (-1/(1-s)+s^(q-1)/(1-s^q))*(1/k) -
    (-1/(1-r)+r^(p-1)/(1-r^p)) =
    (s^(q-1)-(k-(k-1)*s^(q-1))*r^(p-1))/(k*(1-s^q)*(1-r^p))
  rw [hS1]
  have hcan : (-1/(1-s)+s^(q-1)/(1-s^q))*(1/k) -
      (-1/(k*(1-s))+r^(p-1)/(1-r^p)) =
      s^(q-1)/(k*(1-s^q))-r^(p-1)/(1-r^p) := by
    field_simp [hspos,hk0.ne',hSq,hR] <;> ring
  rw [hcan]
  have hpR : r^p=r*r^(p-1) := by
    calc
      _ = r^(1+(p-1)) := by congr 1 <;> ring
      _ = _ := by rw [Real.rpow_add hr.1,Real.rpow_one]
  have hqR : s^q=s*s^(q-1) := by
    calc
      _ = s^(1+(q-1)) := by congr 1 <;> ring
      _ = _ := by rw [Real.rpow_add hS.1,Real.rpow_one]
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero hk0.ne' hSq) hR)).2
  calc
    _ = s^(q-1)*(1-r^p)-r^(p-1)*(k*(1-s^q)) := by
      field_simp [hk0.ne',hSq,hR] <;> ring
    _ = _ := by rw [hpR,hqR]; linear_combination (s^(q-1)*r^(p-1))*hsk

theorem amp_ratio_unique_base {k p q : ℝ} (hk : 1<k)
    (hp : 1<p) (hpq : p<q) :
    ∃ r∈Ioo (0:ℝ) 1, ampDrive k p q r=0 ∧ ∀ x∈Ico 0 1, x≠r →
      baseWeight q (ampBase k x)/baseWeight p x <
        baseWeight q (ampBase k r)/baseWeight p r := by
  obtain ⟨r,hr,hzero,hpos,hneg⟩ := ampDrive_single_crossing hk hp hpq
  have hp0 : 0<p := (by norm_num : (0:ℝ)<1).trans hp
  have hq0 := hp0.trans hpq
  have hC := ampLogRatio_continuousOn hk hp0 hq0
  refine ⟨r,hr,hzero,fun x hx hxr=>?_⟩
  have hrB : r∈Ico (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
  have hbase (x : ℝ) (hx : x∈Ico 0 1) : ampBase k x∈Ico (0:ℝ) 1 :=
    ⟨(ampBase_mem hk hx).1.le,(ampBase_mem hk hx).2⟩
  have heq (x : ℝ) (hx : x∈Ico 0 1) :
      ampLogRatio k p q x=Real.log (baseWeight q (ampBase k x)/baseWeight p x) := by
    unfold ampLogRatio
    rw [baseLogWeight_eq hq0 (hbase x hx),baseLogWeight_eq hp0 hx,
      Real.log_div (baseWeight_pos hq0 (hbase x hx)).ne' (baseWeight_pos hp0 hx).ne']
  apply (Real.log_lt_log_iff
    (div_pos (baseWeight_pos hq0 (hbase x hx)) (baseWeight_pos hp0 hx))
    (div_pos (baseWeight_pos hq0 (hbase r hrB)) (baseWeight_pos hp0 hrB))).mp
  rw [← heq x hx,← heq r hrB]
  rcases lt_or_gt_of_ne hxr with hxlt|hxgt
  · have hM : StrictMonoOn (ampLogRatio k p q) (Icc 0 r) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hC.mono fun _ h=>⟨h.1,h.2.trans_lt hr.2⟩)
      intro t ht
      rw [interior_Icc] at ht
      have htI : t∈Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans hr.2⟩
      rw [ampLogRatio_deriv hk hp0 hq0 htI]
      exact div_pos (hpos t ⟨ht.1.le,ht.2⟩)
        (mul_pos (mul_pos (show 0<k by linarith)
          (one_sub_rpow_pos hq0 (hbase t ⟨htI.1.le,htI.2⟩)))
          (one_sub_rpow_pos hp0 ⟨htI.1.le,htI.2⟩))
    exact hM ⟨hx.1,hxlt.le⟩ (right_mem_Icc.mpr hr.1.le) hxlt
  · have hM : StrictAntiOn (ampLogRatio k p q) (Icc r x) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (hC.mono fun _ h=>⟨hr.1.le.trans h.1,h.2.trans_lt hx.2⟩)
      intro t ht
      rw [interior_Icc] at ht
      have htI : t∈Ioo (0:ℝ) 1 := ⟨hr.1.trans ht.1,ht.2.trans hx.2⟩
      rw [ampLogRatio_deriv hk hp0 hq0 htI]
      exact div_neg_of_neg_of_pos (hneg t ⟨ht.1,htI.2⟩)
        (mul_pos (mul_pos (show 0<k by linarith)
          (one_sub_rpow_pos hq0 (hbase t ⟨htI.1.le,htI.2⟩)))
          (one_sub_rpow_pos hp0 ⟨htI.1.le,htI.2⟩))
    exact hM (left_mem_Icc.mpr hxgt.le) (right_mem_Icc.mpr hxgt.le) hxgt

theorem ampBase_meanBase {k n : ℝ} (hk : 1<k) (hn : 0≤n) :
    ampBase k (meanBase n)=meanBase (k*n+k-1) := by
  have hk0 : 0<k := by linarith
  have h₁ : 1+n≠0 := by linarith
  have h₂ : 1+(k*n+k-1)≠0 := by nlinarith [mul_nonneg hk0.le hn]
  unfold ampBase meanBase
  field_simp [h₁,h₂,hk0.ne'] <;> ring

theorem pure_amplifier_unique_thermal_mean {k p q : ℝ} (hk : 1<k)
    (hp : 1<p) (hpq : p<q) :
    ∃ n : ℝ, 0<n ∧ ∀ x≥0, x≠n →
      thermalSchatten q (k*x+k-1)/thermalSchatten p x <
      thermalSchatten q (k*n+k-1)/thermalSchatten p n := by
  obtain ⟨r,hr,_,hm⟩ := amp_ratio_unique_base hk hp hpq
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
  have hxpos : 0≤k*x+k-1 := by nlinarith [mul_nonneg (show 0≤k by linarith) hx]
  have hnpos : 0≤k*n+k-1 := by nlinarith [mul_nonneg (show 0≤k by linarith) hn.le]
  have hb := hm (meanBase x) (meanBase_mem hx) hxr
  rw [← hnr,ampBase_meanBase hk hx,ampBase_meanBase hk hn.le,
    baseWeight_meanBase hp0 hx,baseWeight_meanBase hq0 hxpos,
    baseWeight_meanBase hp0 hn.le,baseWeight_meanBase hq0 hnpos] at hb
  exact hb

#print axioms pure_amplifier_unique_thermal_mean
end
end ThermalScalar
