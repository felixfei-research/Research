import ASEPGenericDyadicGridInterpolation
import ASEPGenericScaledBlockMomentBound
import ASEPGenericAllHorizonGridTightFromBound
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
def asepDyadicGridTime (n i:ℕ):NNReal:=∑j∈Finset.range i,asepDyadicWidth n
theorem asepDyadicGridTimeFormula (n i:ℕ):asepDyadicGridTime n i=(i:NNReal)/((2:NNReal)^n):=by simp [asepDyadicGridTime,asepDyadicWidth,div_eq_mul_inv,nsmul_eq_mul]
def asepPhysicalScaledPath {Ω:Type*} (F:Fin 2→NNReal→Ω→ℝ)(r:ℝ)(z:Ω)(k:Fin 2)(t:ASEPBrownianInterval):ℝ:=
  r⁻¹*F k ((r^2).toNNReal*t.val.toNNReal) z
theorem asepDyadicPrefixTelescoping (n:ℕ)(j:Fin (2^n))(f:ℕ→ℝ):
    (∑i:Fin (2^n),if i.val<j.val then f (i.val+1)-f i.val else 0)=f j.val-f 0:=by
  rw [Finset.sum_fin_eq_sum_range]
  have he(i:ℕ)(hi:i∈Finset.range (2^n)):(if h:i<2^n then if (⟨i,h⟩:Fin (2^n)).val<j.val then f ((⟨i,h⟩:Fin (2^n)).val+1)-f (⟨i,h⟩:Fin (2^n)).val else 0 else 0)=if i<j.val then f (i+1)-f i else 0:=by simp [Finset.mem_range.mp hi]
  rw [Finset.sum_congr rfl he,←Finset.sum_filter]
  have h:(Finset.range (2^n)).filter (fun i=>i<j.val)=Finset.range j.val:=by ext i;simp;exact fun hi=>hi.trans j.isLt
  rw [h]
  have H:∀N:ℕ,(∑i∈Finset.range N,(f (i+1)-f i))=f N-f 0:=by
    intro N;induction N with
    | zero=>simp
    | succ N ih=>rw [Finset.sum_range_succ,ih];ring
  exact H j.val
theorem asepPhysicalDyadicInterpolationBound {Ω:Type*} (F:Fin 2→NNReal→Ω→ℝ)(r:ℝ)(hr:0<r)(z:Ω)
    (n:ℕ)(k:Fin 2)(ε:ℝ)(hε:0≤ε)(h0:F k 0 z=0)
    (hg:z∉actualPalmScaledGridModulusEvent (F k) (r^2).toNNReal (2^n) ε)(t:ASEPBrownianInterval):
    |asepPhysicalScaledPath F r z k t-asepDyadicReconstructAxis n (asepScaledBlockIncrement F (asepDyadicGridTime n) (2^n) r z) k t|≤2*ε:=by
  obtain ⟨j,hj1,hj2⟩:=asepDyadicGridCell n t
  let T:NNReal:=(r^2).toNNReal
  let Δ:=T/(2^n:ℕ)
  let X:=fun i:ℕ=>r⁻¹*F k ((i:NNReal)*Δ) z
  have hX0:X 0=0:=by simp [X,h0]
  have hX(i:Fin (2^n)):asepScaledBlockIncrement F (asepDyadicGridTime n) (2^n) r z (i,k)=X (i.val+1)-X i.val:=by
    unfold asepScaledBlockIncrement X Δ T
    rw [asepDyadicGridTimeFormula,asepDyadicGridTimeFormula]
    push_cast
    have he(v:NNReal):r.toNNReal^2*(v/(2:NNReal)^n)=v*(r.toNNReal^2/(2:NNReal)^n):=by rw [div_eq_mul_inv,div_eq_mul_inv];ring
    rw [Real.toNNReal_pow hr.le,he,he]
    ring
  rw [asepDyadicReconstructWithinCell n _ k t j hj1 hj2]
  simp_rw [hX]
  rw [asepDyadicPrefixTelescoping,hX0,sub_zero]
  have hrt:Real.sqrt (T:ℝ)=r:=by unfold T;rw [Real.coe_toNNReal _ (by positivity),Real.sqrt_sq hr.le]
  have hcell:((j.val:NNReal)*Δ)≤T*t.val.toNNReal ∧ T*t.val.toNNReal≤((j.val:NNReal)+1)*Δ:=by
    have hm:0<(2:ℝ)^n:=by positivity
    have hm':(2^n:ℕ)>0:=by positivity
    have hl:(j.val:ℝ)/(2:ℝ)^n≤t.val:=(div_le_iff₀ hm).mpr (by linarith)
    have hu:t.val≤((j.val:ℝ)+1)/(2:ℝ)^n:=(le_div_iff₀ hm).mpr (by linarith)
    constructor
    · change (((j.val:NNReal)*Δ:NNReal):ℝ)≤((T*t.val.toNNReal:NNReal):ℝ)
      push_cast
      rw [Real.coe_toNNReal _ t.property.1]
      unfold Δ;push_cast
      rw [show (j.val:ℝ)*((T:ℝ)/(2:ℝ)^n)=(T:ℝ)*((j.val:ℝ)/(2:ℝ)^n) by ring]
      exact mul_le_mul_of_nonneg_left hl T.coe_nonneg
    · change ((T*t.val.toNNReal:NNReal):ℝ)≤((((j.val:NNReal)+1)*Δ:NNReal):ℝ)
      push_cast
      rw [Real.coe_toNNReal _ t.property.1]
      unfold Δ;push_cast
      rw [show ((j.val:ℝ)+1)*((T:ℝ)/(2:ℝ)^n)=(T:ℝ)*(((j.val:ℝ)+1)/(2:ℝ)^n) by ring]
      exact mul_le_mul_of_nonneg_left hu T.coe_nonneg
  let t0:=T*t.val.toNNReal-(j.val:NNReal)*Δ
  have ht0:t0≤Δ:=by exact (tsub_le_iff_right).2 (by simpa [add_mul,add_comm] using hcell.2)
  have he0:(j.val:NNReal)*Δ+t0=T*t.val.toNNReal:=add_tsub_cancel_of_le hcell.1
  have he1:(j.val:NNReal)*Δ+Δ=((j.val+1:ℕ):NNReal)*Δ:=by push_cast;ring
  have hgood(s:NNReal)(hs:s≤Δ):|F k ((j.val:NNReal)*Δ+s) z-F k ((j.val:NNReal)*Δ) z|≤ε*r:=by
    rw [←hrt]
    exact le_of_not_gt (fun hb=>hg ⟨j,s,hs,hb⟩)
  have h1:=hgood t0 ht0
  rw [he0] at h1
  have h2:=hgood Δ le_rfl
  rw [he1] at h2
  have hScale(a b:ℝ)(h:|a-b|≤ε*r):|r⁻¹*a-r⁻¹*b|≤ε:=by
    rw [←mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr hr.le)]
    calc _≤r⁻¹*(ε*r):=mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)
         _=ε:=by field_simp
  have hA:|asepPhysicalScaledPath F r z k t-X j.val|≤ε:=hScale _ _ h1
  have hB:|X (j.val+1)-X j.val|≤ε:=hScale _ _ (by simpa using h2)
  have hc:0≤(2:ℝ)^n*t.val-j.val:=sub_nonneg.mpr hj1
  have hd:(2:ℝ)^n*t.val-j.val≤1:=by linarith
  rw [show asepPhysicalScaledPath F r z k t-(X j.val+(X (j.val+1)-X j.val)*((2:ℝ)^n*t.val-j.val))=
      (asepPhysicalScaledPath F r z k t-X j.val)-(X (j.val+1)-X j.val)*((2:ℝ)^n*t.val-j.val) by ring]
  calc
    _≤|asepPhysicalScaledPath F r z k t-X j.val|+|(X (j.val+1)-X j.val)*((2:ℝ)^n*t.val-j.val)|:=abs_sub _ _
    _≤2*ε:=by rw [abs_mul,abs_of_nonneg hc];nlinarith [mul_le_mul hB hd hc hε]
#print axioms asepDyadicGridTimeFormula
#print axioms asepDyadicPrefixTelescoping
#print axioms asepPhysicalDyadicInterpolationBound
end
end ASEPTwoPin
