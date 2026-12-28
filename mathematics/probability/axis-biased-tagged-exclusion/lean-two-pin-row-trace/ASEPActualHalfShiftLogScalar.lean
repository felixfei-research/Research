import ASEPActualSeparatedLogDisk
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem scaledLogSquare (A d r:ℝ) (hA:0≤A) (hd:0<d) (hr:0<r) (hrd:r≤d):
    r*(Real.log (2+A/r^2))^2≤130*d*(Real.log (2+A/d^2))^2:=by
  let x:=r/d
  let L:=Real.log (2+A/d^2)
  let l:=Real.log x⁻¹
  have hx:0<x:=div_pos hr hd
  have hx1:x≤1:=(div_le_one₀ hd).2 hrd
  have hL:1/2≤L:=by
    unfold L
    apply log_two_half.trans
    apply Real.log_le_log (by norm_num)
    have h:0≤A/d^2:=by positivity
    linarith
  have hl:0≤l:=Real.log_nonneg ((one_le_inv₀ hx).2 hx1)
  have hxlog:x*l^2≤4:=by
    have hs:0<√x:=Real.sqrt_pos.2 hx
    have hsq:√x^2=x:=Real.sq_sqrt hx.le
    have he:l=2*Real.log (√x)⁻¹:=by
      unfold l
      rw [←hsq,←inv_pow,Real.log_pow]
      norm_num
    have hlog:=Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    have hmul:√x*l≤2:=by
      rw [he]
      have hh:=mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg x)
      have hcalc:√x*((√x)⁻¹-1)=1-√x:=by field_simp
      rw [hcalc] at hh
      nlinarith [Real.sqrt_nonneg x]
    have hn:0≤√x*l:=mul_nonneg (Real.sqrt_nonneg _) hl
    have hsc: (√x*l)^2≤(2:ℝ)^2:=(sq_le_sq₀ hn (by norm_num)).2 hmul
    rw [mul_pow,hsq] at hsc
    nlinarith
  have he:r=d*x:=by unfold x;field_simp
  have hlog:Real.log (2+A/r^2)≤L+2*l:=by
    unfold L l
    have he2:2*Real.log x⁻¹=Real.log (x⁻¹^2):=by rw [Real.log_pow];norm_num
    rw [he2,←Real.log_mul (by positivity:2+A/d^2≠0) (by positivity:x⁻¹^2≠0)]
    apply Real.log_le_log (by positivity)
    have heq:(2+A/d^2)*x⁻¹^2=2*x⁻¹^2+A/r^2:=by unfold x;field_simp
    rw [heq]
    have hxi:1≤x⁻¹:=(one_le_inv₀ hx).2 hx1
    nlinarith [sq_nonneg (x⁻¹-1)]
  have hlog0:0≤Real.log (2+A/r^2):=by
    apply Real.log_nonneg
    have hh:0≤A/r^2:=by positivity
    linarith
  have hsq:(Real.log (2+A/r^2))^2≤(L+2*l)^2:=(sq_le_sq₀ hlog0 (by linarith)).2 hlog
  have hsplit:(L+2*l)^2≤2*L^2+8*l^2:=by nlinarith [sq_nonneg (L-2*l)]
  calc
    _ ≤ r*(2*L^2+8*l^2):=mul_le_mul_of_nonneg_left (hsq.trans hsplit) hr.le
    _ = d*(2*(x*L^2)+8*(x*l^2)):=by rw [he];ring
    _ ≤ d*(2*L^2+32):=by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have hxL:x*L^2≤L^2:=by nlinarith [mul_le_mul_of_nonneg_right hx1 (sq_nonneg L)]
      nlinarith
    _ ≤ _ :=by
      change d*(2*L^2+32)≤130*d*L^2
      rw [show 130*d*L^2=d*(130*L^2) by ring]
      apply mul_le_mul_of_nonneg_left _ hd.le
      nlinarith [sq_nonneg (L-1/2)]

theorem actualHalfShift_axis_le (p:UnitTorus2) (j:Fin 2):
    |Real.sin (actualPrincipalCoord (p j)/2)|≤physicalMomentumRadius p/2:=by
  have hR:|actualPrincipalCoord (p j)|≤physicalMomentumRadius p:=by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
    rw [sq_abs]
    rw [Real.sq_sqrt (by positivity)]
    fin_cases j
    · change (actualPrincipalCoord (p 0))^2≤(actualPrincipalCoord (p 0))^2+(actualPrincipalCoord (p 1))^2;nlinarith [sq_nonneg (actualPrincipalCoord (p 1))]
    · change (actualPrincipalCoord (p 1))^2≤(actualPrincipalCoord (p 0))^2+(actualPrincipalCoord (p 1))^2;nlinarith [sq_nonneg (actualPrincipalCoord (p 0))]
  have h:|Real.sin (actualPrincipalCoord (p j)/2)|≤|actualPrincipalCoord (p j)/2|:=Real.abs_sin_le_abs
  rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at h
  linarith


theorem actualHalfShiftScalarBound (n:ℕ) (hn:0<n) (p:UnitTorus2) (j:Fin 2) (lam δ:ℝ)
    (hlam:0<lam) (hδ:0<δ) (hδ1:δ≤1) (hgap:(physicalMomentumRadius p)^2/(4*(n:ℝ))≤lam):
    ENNReal.ofReal (|Real.sin (actualPrincipalCoord (p j)/2)|)*
      (∫⁻ q:UnitTorus2 in shiftedRadiusDisk p δ,ENNReal.ofReal (referenceFiberLog n (p+q)/(lam+scalarTorusSymbol q)))≤
      ENNReal.ofReal (8320*δ*(Real.log (2+(n:ℝ)/δ^2))^2):=by
  let R:=physicalMomentumRadius p
  let L:=Real.log (2+(n:ℝ)/δ^2)
  let S:=|Real.sin (actualPrincipalCoord (p j)/2)|
  have hR0:0≤R:=Real.sqrt_nonneg _
  have hS:S≤R/2:=actualHalfShift_axis_le p j
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hL:1/2≤L:=by
    unfold L
    apply log_two_half.trans
    apply Real.log_le_log (by norm_num)
    have h:0≤(n:ℝ)/δ^2:=by positivity
    linarith
  by_cases hzero:R=0
  · have hS0:S=0:=by have hh:0≤S:=abs_nonneg _;rw [hzero] at hS;linarith
    change ENNReal.ofReal S*_≤_
    rw [hS0,ENNReal.ofReal_zero,zero_mul]
    exact zero_le _
  · have hR:0<R:=lt_of_le_of_ne hR0 (Ne.symm hzero)
    by_cases hnear:R≤2*δ
    · have hbound: (n:ℝ)/lam≤4*(n:ℝ)^2/R^2:=by
        have ht:(n:ℝ)/lam≤(n:ℝ)/(R^2/(4*(n:ℝ))):=by gcongr
        have he:(n:ℝ)/(R^2/(4*(n:ℝ)))=4*(n:ℝ)^2/R^2:=by field_simp
        rw [he] at ht;exact ht
      have hlog:Real.log (2+(n:ℝ)/lam)≤Real.log (2+4*(n:ℝ)^2/R^2):=Real.log_le_log (by positivity) (by linarith)
      have hlog0:0≤Real.log (2+(n:ℝ)/lam):=by
        apply Real.log_nonneg
        have h:0≤(n:ℝ)/lam:=by positivity
        linarith
      have hslog:(Real.log (2+(n:ℝ)/lam))^2≤(Real.log (2+4*(n:ℝ)^2/R^2))^2:=
        (sq_le_sq₀ hlog0 (hlog0.trans hlog)).2 hlog
      have hsc:=scaledLogSquare (4*(n:ℝ)^2) (2*δ) R (by positivity) (by positivity) hR hnear
      have hbase:Real.log (2+4*(n:ℝ)^2/(2*δ)^2)≤2*L:=by
        have he:4*(n:ℝ)^2/(2*δ)^2=(n:ℝ)^2/δ^2:=by ring_nf
        rw [he]
        unfold L
        have he2:2*Real.log (2+(n:ℝ)/δ^2)=Real.log ((2+(n:ℝ)/δ^2)^2):=by rw [Real.log_pow];norm_num
        rw [he2]
        apply Real.log_le_log (by positivity)
        have hδsq:δ^2≤1:=by nlinarith
        have hn':0≤(n:ℝ)/δ^2:=by positivity
        have hh:(n:ℝ)^2/δ^2≤((n:ℝ)/δ^2)^2:=by
          rw [div_pow]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [sq_nonneg δ])
        nlinarith
      have hbase0:0≤Real.log (2+4*(n:ℝ)^2/(2*δ)^2):=by
        apply Real.log_nonneg
        have h:0≤4*(n:ℝ)^2/(2*δ)^2:=by positivity
        linarith
      have hbaseSq:(Real.log (2+4*(n:ℝ)^2/(2*δ)^2))^2≤(2*L)^2:=(sq_le_sq₀ hbase0 (by linarith)).2 hbase
      have hglobal:=actualShiftedLogGreen n hn lam hlam p
      have hrestrict:(∫⁻ q:UnitTorus2 in shiftedRadiusDisk p δ,ENNReal.ofReal (referenceFiberLog n (p+q)/(lam+scalarTorusSymbol q)))≤
        ENNReal.ofReal (16*(Real.log (2+(n:ℝ)/lam))^2):=(lintegral_mono' Measure.restrict_le_self le_rfl).trans hglobal
      apply le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hS) hrestrict)
      rw [←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h1:R*(Real.log (2+(n:ℝ)/lam))^2≤R*(Real.log (2+4*(n:ℝ)^2/R^2))^2:=mul_le_mul_of_nonneg_left hslog hR0
      have h2:130*(2*δ)*(Real.log (2+4*(n:ℝ)^2/(2*δ)^2))^2≤130*(2*δ)*(2*L)^2:=mul_le_mul_of_nonneg_left hbaseSq (by positivity)
      have h3:=h1.trans (hsc.trans h2)
      change R/2*(16*(Real.log (2+(n:ℝ)/lam))^2)≤8320*δ*L^2
      linarith
    · have hsep:2*δ≤R:=le_of_lt (lt_of_not_ge hnear)
      have hb:=actualSeparatedLogDiskIntegral n p δ lam hδ hδ1 hlam.le hsep
      apply le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hS) hb)
      rw [←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hLδ:Real.log (2+(n:ℝ)/δ)≤L:=by
        unfold L
        apply Real.log_le_log (by positivity)
        gcongr
        nlinarith
      have hLδ0:0≤Real.log (2+(n:ℝ)/δ):=by
        apply Real.log_nonneg
        have h:0≤(n:ℝ)/δ:=by positivity
        linarith
      have hcancel:R/2*(80*δ^2*Real.log (2+(n:ℝ)/δ)/R^2)=40*δ^2*Real.log (2+(n:ℝ)/δ)/R:=by field_simp;ring
      change R/2*(80*δ^2*Real.log (2+(n:ℝ)/δ)/R^2)≤8320*δ*L^2
      rw [hcancel]
      have hratio:δ/R≤1/2:=(div_le_iff₀ hR).2 (by linarith)
      have h1:40*δ^2*Real.log (2+(n:ℝ)/δ)/R≤20*δ*Real.log (2+(n:ℝ)/δ):=by
        calc
          _=40*δ*Real.log (2+(n:ℝ)/δ)*(δ/R):=by ring
          _≤40*δ*Real.log (2+(n:ℝ)/δ)*(1/2):=mul_le_mul_of_nonneg_left hratio (by positivity)
          _=_:=by ring
      have h2:20*δ*Real.log (2+(n:ℝ)/δ)≤20*δ*L:=mul_le_mul_of_nonneg_left hLδ (by positivity)
      have h3:20*δ*L≤40*δ*L^2:=by nlinarith [mul_nonneg hδ.le (show 0≤L*(2*L-1) by nlinarith [sq_nonneg (L-1/2)])]
      exact h1.trans (h2.trans (h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num: (40:ℝ)≤8320) hδ.le) (sq_nonneg L))))

#print axioms scaledLogSquare
#print axioms actualHalfShift_axis_le
#print axioms actualHalfShiftScalarBound
end
end ASEPTwoPin
