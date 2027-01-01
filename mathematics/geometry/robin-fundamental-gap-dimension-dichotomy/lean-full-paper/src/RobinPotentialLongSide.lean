import RobinDivergentPotential
noncomputable section
open Set Filter
open scoped Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1100000
def alignedLongSidePoint (K : DiameterAlignedBody) (t:ℝ):=
  if alignedMaxWidthPoint K≤1/2 then alignedMaxWidthPoint K+t else alignedMaxWidthPoint K-t
theorem aligned_long_side_spec (K : DiameterAlignedBody) {t : ℝ} (ht : 0≤t) (ht' : t≤1/4) :
    alignedLongSidePoint K t∈Ioo (0:ℝ) 1 ∧
    |alignedLongSidePoint K t-alignedMaxWidthPoint K|=t ∧
    (1-2*t)*alignedThickness K≤K.width (alignedLongSidePoint K t) := by
  let m:=alignedMaxWidthPoint K
  let e:=alignedThickness K
  have hm: m∈Ioo (0:ℝ) 1:=(aligned_thickness_spec K).1
  have he:0<e:=(aligned_thickness_spec K).2.1
  unfold alignedLongSidePoint
  change (if m≤1/2 then m+t else m-t)∈Ioo (0:ℝ) 1 ∧ _ ∧ _
  split_ifs with h
  · refine ⟨⟨by linarith [hm.1],by linarith [hm.2]⟩,by simp [m,abs_of_nonneg ht],?_⟩
    let b:=t/(1-m)
    have hb : 0≤b:=div_nonneg ht (by linarith [hm.2])
    have hb2 : b≤2*t:=(div_le_iff₀ (by linarith [hm.2] : 0<1-m)).mpr (by nlinarith [mul_nonneg ht (show 0≤1-2*m by linarith)])
    have hb1 : b≤1:=by linarith
    have H:=K.width_concave.2 (Ioo_subset_Icc_self hm) (show (1:ℝ)∈Icc 0 1 by norm_num)
      (sub_nonneg.mpr hb1) hb (show 1-b+b=1 by ring)
    simp only [smul_eq_mul,mul_one,K.width_endpoints.2,mul_zero,add_zero] at H
    have hEq : (1-b)*m+b=m+t:=by dsimp [b];field_simp [show 1-m≠0 by linarith [hm.2]];ring
    rw [hEq] at H
    change (1-b)*e≤K.width (m+t) at H
    exact (mul_le_mul_of_nonneg_right (by linarith : 1-2*t≤1-b) he.le).trans H
  · refine ⟨⟨by linarith [hm.1],by linarith [hm.2]⟩,by simp [m,abs_of_nonneg ht],?_⟩
    let b:=t/m
    have hb : 0≤b:=div_nonneg ht hm.1.le
    have hb2 : b≤2*t:=(div_le_iff₀ hm.1).mpr (by nlinarith [mul_nonneg ht (show 0≤2*m-1 by linarith)])
    have hb1 : b≤1:=by linarith
    have H:=K.width_concave.2 (Ioo_subset_Icc_self hm) (show (0:ℝ)∈Icc 0 1 by norm_num)
      (sub_nonneg.mpr hb1) hb (show 1-b+b=1 by ring)
    simp only [smul_eq_mul,mul_zero,K.width_endpoints.1,add_zero] at H
    have hEq : (1-b)*m=m-t:=by dsimp [b];field_simp [hm.1.ne']
    rw [hEq] at H
    change (1-b)*e≤K.width (m-t) at H
    exact (mul_le_mul_of_nonneg_right (by linarith : 1-2*t≤1-b) he.le).trans H
theorem aligned_long_side_potential (K : DiameterAlignedBody) {β t : ℝ}
    (hβ : 0<β) (ht : 0≤t) (ht' : t≤1/4) :
    alignedPotential K β (alignedLongSidePoint K t)≤16*alignedThreshold K β*t := by
  let e:=alignedThickness K
  let x:=alignedLongSidePoint K t
  let w:=K.width x
  let ν:=alignedThreshold K β
  have hE:0<e:=(aligned_thickness_spec K).2.1
  have H:=aligned_long_side_spec K ht ht'
  have hW:0<w:=sub_pos.mpr (aligned_width_positive K H.1)
  have hM:w≤e:=(aligned_thickness_spec K).2.2 _ (Ioo_subset_Icc_self H.1)
  have hν:0<ν:=aligned_threshold_pos K hβ
  have hL : 0<1-2*t:=by linarith
  have hDiv : e/w≤1/(1-2*t):=by
    rw [div_le_div_iff₀ hW hL]
    nlinarith [H.2.2]
  have hQ := (slice_mu_width_comparison hβ hW hM).2
  change sliceUnitMu β w≤(e/w)^2*ν at hQ
  have hA : (1/(1-2*t))^2≤1+16*t := by
    rw [div_pow,one_pow,div_le_iff₀ (sq_pos_of_pos hL)]
    have h1 : 1/4≤(1-2*t)^2:=by nlinarith
    have h2:=mul_le_mul_of_nonneg_left h1 (show 0≤16*t by positivity)
    nlinarith [sq_nonneg t]
  have hQ' := (pow_le_pow_left₀ (div_nonneg hE.le hW.le) hDiv 2).trans hA
  have hN:=hQ.trans (mul_le_mul_of_nonneg_right hQ' hν.le)
  change sliceUnitMu β w-ν≤16*ν*t
  linarith
#print axioms aligned_long_side_spec
#print axioms aligned_long_side_potential
end RobinFull
