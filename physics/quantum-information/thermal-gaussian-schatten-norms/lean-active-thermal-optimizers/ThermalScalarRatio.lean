import ThermalScalarLossRoot
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Set Filter
open scoped Topology
namespace ThermalScalar
noncomputable section

def baseWeight (p r : ℝ) := (1-r)/(1-r^p)^(p⁻¹)
def baseLogWeight (p r : ℝ) := Real.log (1-r)-p⁻¹*Real.log (1-r^p)
def baseThermalRate (p r : ℝ) := -1/(1-r)+r^(p-1)/(1-r^p)

theorem one_sub_rpow_pos {p r : ℝ} (hp : 0<p) (hr : r∈Ico 0 1) : 0<1-r^p := by
  apply sub_pos.mpr
  simpa using Real.rpow_lt_rpow hr.1 hr.2 hp

theorem baseWeight_pos {p r : ℝ} (hp : 0<p) (hr : r∈Ico 0 1) : 0<baseWeight p r :=
  div_pos (sub_pos.mpr hr.2) (Real.rpow_pos_of_pos (one_sub_rpow_pos hp hr) _)

theorem baseLogWeight_eq {p r : ℝ} (hp : 0<p) (hr : r∈Ico 0 1) :
    baseLogWeight p r = Real.log (baseWeight p r) := by
  unfold baseLogWeight baseWeight
  rw [Real.log_div (sub_ne_zero.mpr hr.2.ne') (Real.rpow_pos_of_pos (one_sub_rpow_pos hp hr) _).ne',
    Real.log_rpow (one_sub_rpow_pos hp hr)]

theorem baseLogWeight_continuousOn {p : ℝ} (hp : 0<p) :
    ContinuousOn (baseLogWeight p) (Ico 0 1) := by
  unfold baseLogWeight
  have h₁ : ContinuousOn (fun r : ℝ=>1-r) (Ico 0 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have h₂ : ContinuousOn (fun r : ℝ=>1-r^p) (Ico 0 1) :=
    (continuous_const.sub (Real.continuous_rpow_const hp.le)).continuousOn
  exact (h₁.log fun _ hr=>(sub_pos.mpr hr.2).ne').sub
    (continuousOn_const.mul (h₂.log fun _ hr=>(one_sub_rpow_pos hp hr).ne'))

theorem hasDerivAt_baseLogWeight {p r : ℝ} (hp : 0<p) (hr : r∈Ioo 0 1) :
    HasDerivAt (baseLogWeight p) (baseThermalRate p r) r := by
  have h₁ : HasDerivAt (fun r : ℝ=>1-r) (-1) r := by
    simpa using (hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r)
  have h₂ : HasDerivAt (fun r : ℝ=>1-r^p) (-(p*r^(p-1))) r := by
    simpa using (hasDerivAt_const r (1:ℝ)).sub
      (Real.hasDerivAt_rpow_const (p:=p) (Or.inl hr.1.ne'))
  convert (h₁.log (sub_pos.mpr hr.2).ne').sub
    ((h₂.log (one_sub_rpow_pos hp ⟨hr.1.le,hr.2⟩).ne').const_mul p⁻¹) using 1
  unfold baseThermalRate
  field_simp [hp.ne',(sub_pos.mpr hr.2).ne',(one_sub_rpow_pos hp ⟨hr.1.le,hr.2⟩).ne'] <;> ring

def lossLogRatio (ell p q r : ℝ) := baseLogWeight q (lossBase ell r)-baseLogWeight p r

theorem lossLogRatio_continuousOn {ell p q : ℝ} (he : 0<ell) (hE : ell≤1)
    (hp : 0<p) (hq : 0<q) : ContinuousOn (lossLogRatio ell p q) (Ico 0 1) := by
  apply ((baseLogWeight_continuousOn hq).comp
      ((lossBase_continuousOn he hE).mono fun _ h=> ⟨h.1,h.2.le⟩) ?_).sub
    (baseLogWeight_continuousOn hp)
  exact fun r h=>⟨(lossBase_mem he hE ⟨h.1,h.2.le⟩).1,lossBase_lt_one he hE h.2⟩

theorem lossLogRatio_deriv {ell p q r : ℝ} (he : 0<ell) (hE : ell≤1)
    (hp : 0<p) (hq : 0<q) (hr : r∈Ioo 0 1) :
    deriv (lossLogRatio ell p q) r =
      lossDiff ell p q r/(lossDenom ell r*(1-(lossBase ell r)^q)*(1-r^p)) := by
  have hd := lossDenom_pos he hE hr.2.le
  have hS : lossBase ell r∈Ioo 0 1 :=
    ⟨lossBase_pos he hE hr.1 hr.2.le,lossBase_lt_one he hE hr.2⟩
  have hin := hasDerivAt_baseLogWeight hp hr
  have hout := (hasDerivAt_baseLogWeight hq hS).comp r (hasDerivAt_lossBase hd)
  change deriv (baseLogWeight q ∘ lossBase ell - baseLogWeight p) r = _
  rw [(hout.sub hin).deriv]
  unfold baseThermalRate lossDiff
  let s := lossBase ell r
  let D := lossDenom ell r
  have hnD : D≠0 := hd.ne'
  have hs : s*D = ell*r := div_mul_cancel₀ _ hd.ne'
  have hs1 : (1-s)*D=1-r := by
    rw [sub_mul,one_mul,hs]
    unfold D lossDenom
    ring
  have hsp : s*s^(q-1)=s^q := by
    nth_rw 1 [← Real.rpow_one s]
    rw [← Real.rpow_add hS.1]
    congr 1 <;> ring
  have hrp : r*r^(p-1)=r^p := by
    nth_rw 1 [← Real.rpow_one r]
    rw [← Real.rpow_add hr.1]
    congr 1 <;> ring
  have hqD : D*(1-s^q)=1-r*((1-ell)+ell*s^(q-1)) := by
    rw [← hsp, mul_sub, mul_one]
    calc
      _ = D-(s*D)*s^(q-1) := by ring
      _ = _ := by rw [hs]; unfold D lossDenom; ring
  have hB : 1-r*((1-ell)+ell*s^(q-1))≠0 := by
    rw [← hqD]
    exact (mul_pos hd (one_sub_rpow_pos hq ⟨hS.1.le,hS.2⟩)).ne'
  have hR : 1-r^p≠0 := (one_sub_rpow_pos hp ⟨hr.1.le,hr.2⟩).ne'
  have hSq : 1-s^q≠0 := (one_sub_rpow_pos hq ⟨hS.1.le,hS.2⟩).ne'
  change (-1/(1-s)+s^(q-1)/(1-s^q))*(ell/D^2) -
    (-1/(1-r)+r^(p-1)/(1-r^p)) =
      ((1-ell)+ell*s^(q-1)-r^(p-1))/(D*(1-s^q)*(1-r^p))
  have hspos : 0<1-s := sub_pos.mpr hS.2
  have hrpos : 0<1-r := sub_pos.mpr hr.2
  rw [← hs1]
  have hstep : (-1/(1-s)+s^(q-1)/(1-s^q))*(ell/D^2) -
      (-1/((1-s)*D)+r^(p-1)/(1-r^p)) =
      ((1-ell)+ell*s^(q-1))/(D*(1-s^q))-r^(p-1)/(1-r^p) := by
    have hDform : D-ell=(1-ell)*((1-s)*D) := by
      rw [hs1]; unfold D lossDenom; ring
    have hsq1 : D*s^q=ell*r*s^(q-1) := by
      rw [← hsp, ← mul_assoc,mul_comm D s,hs]
    have h1 : -ell/((1-s)*D^2)+1/((1-s)*D)=(1-ell)/D := by
      apply (mul_right_inj' (show ((1-s)*D^2)≠0 by positivity)).mp
      calc
        _ = D-ell := by field_simp [hspos.ne',hnD] <;> ring
        _ = _ := by rw [hDform]; field_simp [hnD] <;> ring
    have h2 : (1-ell)/D + ell*s^(q-1)/(D^2*(1-s^q)) =
        ((1-ell)+ell*s^(q-1))/(D*(1-s^q)) := by
      apply (mul_right_inj' (show (D^2*(1-s^q))≠0 from mul_ne_zero (pow_ne_zero _ hd.ne') hSq)).mp
      calc
        _ = (1-ell)*D*(1-s^q)+ell*s^(q-1) := by field_simp [hnD,hSq] <;> ring
        _ = ((1-ell)+ell*s^(q-1))*D := by
          calc
            _ = (1-ell)*D-(1-ell)*(D*s^q)+ell*s^(q-1) := by ring
            _ = _ := by rw [hsq1]; unfold D lossDenom; ring
        _ = _ := by field_simp [hnD,hSq] <;> ring
    calc
      _ = (-ell/((1-s)*D^2)+1/((1-s)*D)) + ell*s^(q-1)/(D^2*(1-s^q))-
          r^(p-1)/(1-r^p) := by field_simp [hspos.ne',hnD,hSq,hR] <;> ring
      _ = _ := by rw [h1,h2]

  rw [hstep,hqD,← hrp]
  let B := (1-ell)+ell*s^(q-1)
  let U := r^(p-1)
  change B/(1-r*B)-U/(1-r*U)=(B-U)/((1-r*B)*(1-r*U))
  have hBn : 1-r*B≠0 := hB
  have hUn : 1-r*U≠0 := by dsimp only [U]; rwa [hrp]
  have hBnx27 : 1-B*r≠0 := by simpa only [mul_comm B r] using hBn
  have hUnx27 : 1-U*r≠0 := by simpa only [mul_comm U r] using hUn
  field_simp [hBn,hUn,hBnx27,hUnx27] <;> ring

theorem loss_ratio_unique_base {ell p q : ℝ} (he : 0<ell) (hE : ell<1)
    (hp : 1<p) (hpq : p<q) :
    ∃ r∈Ioo (0:ℝ) 1, lossDiff ell p q r=0 ∧ ∀ x∈Ico 0 1, x≠r →
      baseWeight q (lossBase ell x)/baseWeight p x <
        baseWeight q (lossBase ell r)/baseWeight p r := by
  obtain ⟨r,hr,hzero,hpos,hneg⟩ := lossDiff_single_crossing he hE hp hpq
  have hp0 : 0<p := (by norm_num : (0:ℝ)<1).trans hp
  have hq0 := hp0.trans hpq
  have hC := lossLogRatio_continuousOn he hE.le hp0 hq0
  refine ⟨r,hr,hzero,fun x hx hxr=>?_⟩
  have hrB : r∈Ico (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
  have hbase (x : ℝ) (hx : x∈Ico 0 1) : lossBase ell x∈Ico (0:ℝ) 1 :=
    ⟨(lossBase_mem he hE.le ⟨hx.1,hx.2.le⟩).1,lossBase_lt_one he hE.le hx.2⟩
  have heq (x : ℝ) (hx : x∈Ico 0 1) :
      lossLogRatio ell p q x=Real.log (baseWeight q (lossBase ell x)/baseWeight p x) := by
    unfold lossLogRatio
    rw [baseLogWeight_eq hq0 (hbase x hx),baseLogWeight_eq hp0 hx,
      Real.log_div (baseWeight_pos hq0 (hbase x hx)).ne' (baseWeight_pos hp0 hx).ne']
  apply (Real.log_lt_log_iff
    (div_pos (baseWeight_pos hq0 (hbase x hx)) (baseWeight_pos hp0 hx))
    (div_pos (baseWeight_pos hq0 (hbase r hrB)) (baseWeight_pos hp0 hrB))).mp
  rw [← heq x hx,← heq r hrB]
  rcases lt_or_gt_of_ne hxr with hxlt|hxgt
  · have hM : StrictMonoOn (lossLogRatio ell p q) (Icc 0 r) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hC.mono fun _ h=>⟨h.1,h.2.trans_lt hr.2⟩)
      intro t ht
      rw [interior_Icc] at ht
      have htI : t∈Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans hr.2⟩
      rw [lossLogRatio_deriv he hE.le hp0 hq0 htI]
      exact div_pos (hpos t ⟨ht.1.le,ht.2⟩)
        (mul_pos (mul_pos (lossDenom_pos he hE.le htI.2.le)
          (one_sub_rpow_pos hq0 (hbase t ⟨htI.1.le,htI.2⟩)))
          (one_sub_rpow_pos hp0 ⟨htI.1.le,htI.2⟩))
    exact hM ⟨hx.1,hxlt.le⟩ (right_mem_Icc.mpr hr.1.le) hxlt
  · have hM : StrictAntiOn (lossLogRatio ell p q) (Icc r x) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (hC.mono fun _ h=>⟨hr.1.le.trans h.1,h.2.trans_lt hx.2⟩)
      intro t ht
      rw [interior_Icc] at ht
      have htI : t∈Ioo (0:ℝ) 1 := ⟨hr.1.trans ht.1,ht.2.trans hx.2⟩
      rw [lossLogRatio_deriv he hE.le hp0 hq0 htI]
      exact div_neg_of_neg_of_pos (hneg t ⟨ht.1,htI.2⟩)
        (mul_pos (mul_pos (lossDenom_pos he hE.le htI.2.le)
          (one_sub_rpow_pos hq0 (hbase t ⟨htI.1.le,htI.2⟩)))
          (one_sub_rpow_pos hp0 ⟨htI.1.le,htI.2⟩))
    exact hM (left_mem_Icc.mpr hxgt.le) (right_mem_Icc.mpr hxgt.le) hxgt

#print axioms loss_ratio_unique_base
end
end ThermalScalar
