import ThermalScalarActiveMean

open Set Filter
open scoped Topology
namespace ThermalScalar
noncomputable section

def thermalSchattenInfinity (n : ℝ) := (1+n)⁻¹

theorem activeOutMean_nonneg {ell k x : ℝ} (he : 0<ell) (hk : 1≤k) (hx : 0≤x) :
    0≤activeOutMean ell k x := by
  unfold activeOutMean
  exact add_nonneg (mul_nonneg (mul_nonneg (by linarith) he.le) hx) (sub_nonneg.mpr hk)

theorem thermalSchatten_one (n : ℝ) : thermalSchatten 1 n=1 := by simp [thermalSchatten,Real.rpow_one]

theorem thermalSchatten_strictAntiOn_Ici {p : ℝ} (hp : 1<p) :
    StrictAntiOn (thermalSchatten p) (Ici 0) := by
  let f (n : ℝ) := (1+n)^p-n^p
  have hp0 : 0<p := by linarith
  have hpos (n : ℝ) (hn : 0≤n) : 0<f n := by
    dsimp only [f]
    exact sub_pos.mpr (Real.rpow_lt_rpow hn (by linarith) hp0)
  have hf : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact (((Real.continuous_rpow_const hp0.le).comp
        (continuous_const.add continuous_id)).sub (Real.continuous_rpow_const hp0.le)).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      have h₁ := (Real.hasDerivAt_rpow_const (p:=p)
        (Or.inl (show 1+x≠0 by have : 0<x := hx; linarith))).comp x
        ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x))
      have h₂ := Real.hasDerivAt_rpow_const (p:=p) (Or.inl (show 0<x from hx).ne')
      change 0<deriv ((fun n : ℝ => n^p) ∘ (fun n=>1+n) - (fun n=>n^p)) x
      rw [(h₁.sub h₂).deriv]
      have hP := Real.rpow_lt_rpow (show 0≤x from hx.le) (show x<1+x by linarith) (sub_pos.mpr hp)
      simpa only [id_eq,zero_add,mul_one,← mul_sub] using mul_pos hp0 (sub_pos.mpr hP)
  intro x hx y hy hxy
  apply Real.rpow_lt_rpow_of_neg (hpos x hx) (hf hx hy hxy) (neg_lt_zero.mpr (inv_pos.mpr hp0))

theorem active_vacuum_unique_trace_input {ell k q x : ℝ} (he : 0<ell) (hk : 1≤k)
    (hq : 1<q) (hx : 0<x) :
    thermalSchatten q (activeOutMean ell k x)/thermalSchatten 1 x <
      thermalSchatten q (activeOutMean ell k 0)/thermalSchatten 1 0 := by
  rw [thermalSchatten_one,thermalSchatten_one,div_one,div_one]
  have hk0 : 0<k := by linarith
  apply thermalSchatten_strictAntiOn_Ici hq
    (activeOutMean_nonneg he hk le_rfl) (activeOutMean_nonneg he hk hx.le)
  unfold activeOutMean
  nlinarith [mul_pos (mul_pos hk0 he) hx]

theorem active_vacuum_unique_trace_to_infty {ell k x : ℝ} (he : 0<ell) (hk : 1≤k)
    (hx : 0<x) :
    thermalSchattenInfinity (activeOutMean ell k x)/thermalSchatten 1 x <
      thermalSchattenInfinity (activeOutMean ell k 0)/thermalSchatten 1 0 := by
  rw [thermalSchatten_one,thermalSchatten_one,div_one,div_one]
  unfold thermalSchattenInfinity
  apply (inv_lt_inv₀ (by linarith [activeOutMean_nonneg he hk hx.le])
    (by linarith [activeOutMean_nonneg he hk le_rfl])).2
  unfold activeOutMean
  have hk0 : 0<k := by linarith
  nlinarith [mul_pos (mul_pos hk0 he) hx]

def infinityLogRatio (ell k p r : ℝ) :=
  -Real.log k-Real.log (lossDenom ell r)+p⁻¹*Real.log (1-r^p)
def infinityBaseRatio (ell k p r : ℝ) :=
  (1-r^p)^(p⁻¹)/(k*lossDenom ell r)

theorem infinityBaseRatio_pos {ell k p r : ℝ} (he : 0<ell) (hE : ell≤1) (hk : 0<k)
    (hp : 0<p) (hr : r∈Ico 0 1) : 0 < infinityBaseRatio ell k p r :=
  div_pos (Real.rpow_pos_of_pos (one_sub_rpow_pos hp hr) _)
    (mul_pos hk (lossDenom_pos he hE hr.2.le))

theorem infinityLogRatio_eq {ell k p r : ℝ} (he : 0<ell) (hE : ell≤1) (hk : 0<k)
    (hp : 0<p) (hr : r∈Ico 0 1) :
    infinityLogRatio ell k p r=Real.log (infinityBaseRatio ell k p r) := by
  have hd := lossDenom_pos he hE hr.2.le
  have hpw := one_sub_rpow_pos hp hr
  unfold infinityLogRatio infinityBaseRatio
  rw [Real.log_div (Real.rpow_pos_of_pos hpw _).ne' (mul_pos hk hd).ne',
    Real.log_mul hk.ne' hd.ne',Real.log_rpow hpw]
  ring

theorem infinityLogRatio_continuousOn {ell k p : ℝ} (he : 0<ell) (hE : ell≤1)
    (hp : 0<p) : ContinuousOn (infinityLogRatio ell k p) (Ico 0 1) := by
  have hd : ContinuousOn (lossDenom ell) (Ico 0 1) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hP : ContinuousOn (fun r : ℝ=>1-r^p) (Ico 0 1) :=
    (continuous_const.sub (Real.continuous_rpow_const hp.le)).continuousOn
  exact (continuousOn_const.sub (hd.log fun r hr=>(lossDenom_pos he hE hr.2.le).ne')).add
    (continuousOn_const.mul (hP.log fun r hr=>(one_sub_rpow_pos hp hr).ne'))

theorem infinityLogRatio_deriv {ell k p r : ℝ} (he : 0<ell) (hE : ell≤1) (hp : 0<p)
    (hr : r∈Ioo 0 1) :
    deriv (infinityLogRatio ell k p) r =
      ((1-ell)-r^(p-1))/(lossDenom ell r*(1-r^p)) := by
  have hd := lossDenom_pos he hE hr.2.le
  have hP := one_sub_rpow_pos hp ⟨hr.1.le,hr.2⟩
  have hden : HasDerivAt (lossDenom ell) (-(1-ell)) r := by
    simpa [lossDenom] using (hasDerivAt_const r (1:ℝ)).sub ((hasDerivAt_id r).const_mul (1-ell))
  have hPow : HasDerivAt (fun r : ℝ=>1-r^p) (-(p*r^(p-1))) r := by
    simpa using (hasDerivAt_const r (1:ℝ)).sub
      (Real.hasDerivAt_rpow_const (p:=p) (Or.inl hr.1.ne'))
  have heq : HasDerivAt (infinityLogRatio ell k p)
      (0 - (-(1-ell))/lossDenom ell r + p⁻¹*((-(p*r^(p-1)))/(1-r^p))) r :=
    ((hasDerivAt_const r (-Real.log k)).sub (hden.log hd.ne')).add ((hPow.log hP.ne').const_mul _)
  rw [heq.deriv]
  have hpR : r^p=r*r^(p-1) := by
    calc
      _ = r^(1+(p-1)) := by congr 1 <;> ring
      _ = _ := by rw [Real.rpow_add hr.1,Real.rpow_one]
  field_simp [hd.ne',hP.ne',hp.ne']
  rw [hpR]
  unfold lossDenom
  ring

theorem infinity_ratio_unique_base {ell k p : ℝ} (he : 0<ell) (hE : ell≤1) (hk : 0<k)
    (hp : 1<p) :
    let r := (1-ell)^((p-1)⁻¹)
    r∈Ico 0 1 ∧ ∀ x∈Ico 0 1, x≠r→infinityBaseRatio ell k p x < infinityBaseRatio ell k p r := by
  let r := (1-ell)^((p-1)⁻¹)
  have hA : 0≤1-ell := sub_nonneg.mpr hE
  have hp1 : 0<p-1 := sub_pos.mpr hp
  have hp0 : 0<p := by linarith
  have hr : r∈Ico (0:ℝ) 1 := ⟨Real.rpow_nonneg hA _,by
    simpa [r] using Real.rpow_lt_rpow hA (sub_lt_self 1 he) (inv_pos.mpr hp1)⟩
  have hR : r^(p-1)=1-ell := rpow_redo hA hp1
  have hc := infinityLogRatio_continuousOn (k:=k) he hE hp0
  refine ⟨hr,fun x hx hxr=>?_⟩
  apply (Real.log_lt_log_iff (infinityBaseRatio_pos he hE hk hp0 hx)
    (infinityBaseRatio_pos he hE hk hp0 hr)).mp
  rw [← infinityLogRatio_eq he hE hk hp0 hx,← infinityLogRatio_eq he hE hk hp0 hr]
  rcases lt_or_gt_of_ne hxr with h|h
  · have hM : StrictMonoOn (infinityLogRatio ell k p) (Icc 0 r) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono fun t ht=>⟨ht.1,ht.2.trans_lt hr.2⟩)
      intro t ht
      rw [interior_Icc] at ht
      have htI : t∈Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans hr.2⟩
      rw [infinityLogRatio_deriv he hE hp0 htI]
      refine div_pos ?_ (mul_pos (lossDenom_pos he hE htI.2.le)
        (one_sub_rpow_pos hp0 ⟨htI.1.le,htI.2⟩))
      apply sub_pos.mpr
      rw [← hR]
      exact Real.rpow_lt_rpow ht.1.le ht.2 hp1
    exact hM ⟨hx.1,h.le⟩ (right_mem_Icc.mpr hr.1) h
  · have hM : StrictAntiOn (infinityLogRatio ell k p) (Icc r x) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (hc.mono fun t ht=>⟨hr.1.trans ht.1,ht.2.trans_lt hx.2⟩)
      intro t ht
      rw [interior_Icc] at ht
      have htI : t∈Ioo (0:ℝ) 1 := ⟨hr.1.trans_lt ht.1,ht.2.trans hx.2⟩
      rw [infinityLogRatio_deriv he hE hp0 htI]
      refine div_neg_of_neg_of_pos ?_ (mul_pos (lossDenom_pos he hE htI.2.le)
        (one_sub_rpow_pos hp0 ⟨htI.1.le,htI.2⟩))
      apply sub_neg.mpr
      rw [← hR]
      exact Real.rpow_lt_rpow hr.1 ht.1 hp1
    exact hM (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h

theorem infinityRatio_meanBase {ell k p x : ℝ} (he : 0<ell) (hE : ell≤1)
    (hk : 1≤k) (hp : 0<p) (hx : 0≤x) :
    infinityBaseRatio ell k p (meanBase x) =
      thermalSchattenInfinity (activeOutMean ell k x)/thermalSchatten p x := by
  have hk0 : 0<k := by linarith
  have hX : 0<1+x := by linarith
  have hY : 0<1+ell*x := by linarith [mul_nonneg he.le hx]
  have hPow := one_sub_rpow_pos hp (meanBase_mem hx)
  have hYpow := Real.rpow_pos_of_pos hPow p⁻¹
  have hD : lossDenom ell (meanBase x) = (1+ell*x)/(1+x) := by
    unfold lossDenom meanBase
    field_simp [hX.ne'] <;> ring
  have hLin : 1-meanBase x=1/(1+x) := by unfold meanBase; field_simp [hX.ne']; ring
  have hK : 1+activeOutMean ell k x=k*(1+ell*x) := by unfold activeOutMean; ring
  rw [← baseWeight_meanBase hp hx]
  unfold infinityBaseRatio thermalSchattenInfinity baseWeight
  rw [hD,hLin,hK]
  field_simp [hk0.ne',hX.ne',hY.ne',hYpow.ne'] <;> ring

theorem active_unique_thermal_mean_to_infty {ell k p : ℝ} (he : 0<ell) (hE : ell≤1) (hk : 1≤k)
    (hp : 1<p) :
    let r := (1-ell)^((p-1)⁻¹)
    let n := baseMean r
    0≤n ∧ meanBase n=r ∧ ∀ x≥0, x≠n →
      thermalSchattenInfinity (activeOutMean ell k x)/thermalSchatten p x <
      thermalSchattenInfinity (activeOutMean ell k n)/thermalSchatten p n := by
  let r := (1-ell)^((p-1)⁻¹)
  let n := baseMean r
  have hk0 : 0<k := by linarith
  have hp0 : 0<p := by linarith
  obtain ⟨hr,hm⟩ := infinity_ratio_unique_base he hE hk0 hp
  have hn : 0≤n := baseMean_nonneg hr
  have hnr : meanBase n=r := meanBase_baseMean hr
  refine ⟨hn,hnr,fun x hx hnx=>?_⟩
  have hxr : meanBase x≠r := by
    intro H
    apply hnx
    change x = baseMean r
    rw [← H,baseMean_meanBase hx]
  have hb := hm (meanBase x) (meanBase_mem hx) hxr
  change infinityBaseRatio ell k p (meanBase x) < infinityBaseRatio ell k p r at hb
  rw [← hnr,infinityRatio_meanBase he hE hk hp0 hx,infinityRatio_meanBase he hE hk hp0 hn] at hb
  exact hb

#print axioms active_vacuum_unique_trace_input
#print axioms active_vacuum_unique_trace_to_infty
#print axioms active_unique_thermal_mean_to_infty
end
end ThermalScalar
