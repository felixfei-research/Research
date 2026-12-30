import ASEP1DHeightScaleL2Bound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem heightOffCharacteristic_L2Limit (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K) (v:ℝ):
    Tendsto (fun T:NNReal=>(∫a,(heightOffCharacteristicDifference S p ρ v a T)^2∂pathLaw S ρ hρ hρ1 p hp)/(T:ℝ)) atTop (𝓝 0):=by
  obtain ⟨C,hC,H⟩:=heightAffinePointDifference_terminalL2 S hS hSym ρ hρ hρ1 p hp hpos hgen K hK hZ
  let M:=heightKernelSecondMoment S p
  let D:=2*((1+ρ)*M+|heightCharacteristic S ρ p|)
  let A:=(S.card:ℝ)*(∑z∈S,(p z*(z:ℝ))^2)*2
  let Q:=9*(ρ*M+A*(C+5)*(ρ*(1-ρ))^2+ρ*D^2)+6*ρ*(1-ρ)
  have hM:0≤M:=Finset.sum_nonneg fun z _=>mul_nonneg (hp z) (sq_nonneg _)
  have hA:0≤A:=by have hs:0≤∑z∈S,(p z*(z:ℝ))^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _;unfold A;positivity
  have hQ:0≤Q:=by have h:0≤1-ρ:=sub_nonneg.mpr hρ1.le;unfold Q;positivity
  apply tendsto_order.2
  refine ⟨?_,?_⟩
  · intro b hb
    exact Filter.Eventually.of_forall fun T=>hb.trans_le (div_nonneg (integral_nonneg fun _=>sq_nonneg _) (NNReal.coe_nonneg _))
  intro δ hd
  have hnat:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hinv:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hnat
  have hbound:Tendsto (fun n:ℕ=>4096^2*Q/ρ/(n:ℝ)^2) atTop (𝓝 0):=by
    have H0: Tendsto (fun n:ℕ=>((n:ℝ)⁻¹)^2) atTop (𝓝 0):=by simpa using hinv.pow 2
    simpa [div_eq_mul_inv,inv_pow] using H0.const_mul ((4096:ℝ)^2*Q/ρ)
  have hE:∀ᶠ n:ℕ in atTop,4096^2*Q/ρ/(n:ℝ)^2<δ:=(tendsto_order.1 hbound).2 δ hd
  obtain ⟨m,hm⟩:=eventually_atTop.1 hE
  let m0:=max 1 (max m K.natAbs)
  filter_upwards [eventually_gt_atTop (max (1:NNReal) (heightScaleHorizon m0))] with T hT
  obtain ⟨n,hnm,hnT,hnSq⟩:=heightHorizonCover T ((le_max_left _ _).trans_lt hT) m0 ((le_max_right _ _).trans_lt hT)
  have hn:1≤n:=(le_max_left _ _).trans hnm
  have hn0:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have hT0:0<(T:ℝ):=by have h:=(le_max_left _ _).trans_lt hT;exact_mod_cast (show 0<T from zero_lt_one.trans h)
  have hKn:K.natAbs≤n:=((le_max_right m K.natAbs).trans (le_max_right _ _)).trans hnm
  have hZell:∀z∈S,|z|≤((n^8:ℕ):ℤ):=fun z hz=>(hZ z hz).trans (Int.le_natAbs.trans (by exact_mod_cast hKn.trans (Nat.le_pow (by decide:0<8))))
  have H0:=H (n^18) (n^8) (by positivity) (by positivity) hZell ((v-heightCharacteristic S ρ p)*T) T
  have he:∀a,heightAffinePointDifference S p ρ ((v-heightCharacteristic S ρ p)*T) a T=heightOffCharacteristicDifference S p ρ v a T:=by
    intro a
    unfold heightAffinePointDifference heightOffCharacteristicDifference
    rw [show (v-heightCharacteristic S ρ p)*T+heightCharacteristic S ρ p*T=v*T by ring]
  simp_rw [he] at H0
  let I:=∫a,(heightOffCharacteristicDifference S p ρ v a T)^2∂pathLaw S ρ hρ hρ1 p hp
  have hI:0≤I:=integral_nonneg fun _=>sq_nonneg _
  have H1:=div_le_div_of_nonneg_right H0 (pow_nonneg hn0.le 24)
  have H2:=heightScaleL2Bound S p ρ C hρ.le hρ1.le hC.le hp n hn T hnT
  have HI:ρ*I/(n:ℝ)^24≤Q/(n:ℝ)^2:=H1.trans H2
  have hscale:(n:ℝ)^24≤4096^2*(T:ℝ):=by
    have H:=pow_le_pow_left₀ (pow_nonneg hn0.le 12) hnSq 2
    rw [mul_pow,Real.sq_sqrt (NNReal.coe_nonneg T)] at H
    convert H using 1 <;> ring
  have hratio:(ρ*I)/(4096^2*(T:ℝ))≤Q/(n:ℝ)^2:=(div_le_div_of_nonneg_left (mul_nonneg hρ.le hI) (by positivity) hscale).trans HI
  have hr:=mul_le_mul_of_nonneg_left hratio (show 0≤4096^2/ρ by positivity)
  have H3:I/(T:ℝ)≤4096^2*Q/ρ/(n:ℝ)^2:=by
    convert hr using 1
    · field_simp [hρ.ne',hT0.ne']
    · ring
  exact H3.trans_lt (hm n (((le_max_left m K.natAbs).trans (le_max_right _ _)).trans hnm))
#print axioms heightOffCharacteristic_L2Limit
end
end ASEP1D
