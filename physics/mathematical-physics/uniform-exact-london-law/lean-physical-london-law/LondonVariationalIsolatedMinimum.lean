import LondonActualAtomicShellGap
namespace LondonLower
noncomputable section
open Set Filter Metric
open scoped Topology InnerProductSpace
set_option maxHeartbeats 18000000
variable {X H:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def londonVariationalValues (V:Submodule ℝ X)(L:X→L[ℝ] H)(Q:X→ℝ):Set ℝ:=
  {q | ∃u:X,u∈V ∧ ‖L u‖=1 ∧ Q u=q}

/-- A rank-one isolation principle for the bottom of a closed
quadratic form. Unlike a Rellich premise, the hypothesis is a
coercivity estimate on only the kernel of a single nonzero linear
coefficient. The proof constructs a Cauchy minimizing sequence with
fixed ground coefficient; it also proves coefficient-normalized
uniqueness of the minimizer. -/
theorem london_variational_isolated_minimum
    (V:Submodule ℝ X)(hClosed:IsClosed (V:Set X))(L:X→L[ℝ] H)(a:X→L[ℝ] ℝ)
    (Q:X→ℝ)(hQc:Continuous Q)
    (hL:∀u:X,u∈V→L u=0→u=0)
    (ha:∀u:X,|a u|≤‖L u‖)
    (hHom:∀t:ℝ,∀u:X,Q (t•u)=t^2*Q u)
    (hPar:∀u v:X,Q (u+v)+Q (u-v)=2*Q u+2*Q v)
    {A B C:ℝ}(hA:0<A)(hB:0<B)(hC:0<C)
    (hLo:∀u:X,u∈V→A*‖L u‖^2-B*(a u)^2≤Q u)
    (hKer:∀u:X,u∈V→a u=0→∀τ:ℝ,τ≤A/2→C*‖u‖^2≤Q u-τ*‖L u‖^2)
    (hTrial:∃u:X,u∈V ∧ ‖L u‖=1 ∧ Q u<A/2):
    let e:=sInf (londonVariationalValues V L Q)
    ∃u:X,u∈V ∧ ‖L u‖=1 ∧ Q u=e ∧ a u≠0 ∧
      ∀v:X,v∈V→‖L v‖=1→Q v=e→a v≠0 ∧
        (a u)⁻¹•u=(a v)⁻¹•v:=by
  let S:=londonVariationalValues V L Q
  let e:=sInf S
  obtain ⟨u0,hu0,hM0,hQ0⟩:=hTrial
  have hNE:S.Nonempty:=⟨Q u0,⟨u0,hu0,hM0,rfl⟩⟩
  have hbdd:BddBelow S:=by
    refine ⟨A-B,?_⟩
    intro y hy
    obtain ⟨u,hu,hM,hQ⟩:=hy
    have hL:=hLo u hu
    have hAM:|a u|≤1:=by rw [←hM];exact ha u
    have hA2:(a u)^2≤1:=by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hAM 2
    rw [hQ,hM,one_pow] at hL
    have H:=mul_le_mul_of_nonneg_left hA2 hB.le
    linarith only [hL,H]
  have heU:e<A/2:=(csInf_le hbdd ⟨u0,hu0,hM0,rfl⟩).trans_lt hQ0
  let P:=fun u:X=>Q u-e*‖L u‖^2
  have hPc:Continuous P:=hQc.sub (continuous_const.mul (L.continuous.norm.pow 2))
  have hPh(t:ℝ)(u:X):P (t•u)=t^2*P u:=by
    unfold P
    rw [hHom,L.map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have hPpara(u v:X):P (u+v)+P (u-v)=2*P u+2*P v:=by
    unfold P
    rw [L.map_add,L.map_sub,norm_add_sq_real,norm_sub_sq_real]
    have H:=hPar u v
    linarith only [H]
  have hP0:∀u:X,u∈V→0≤P u:=by
    intro u hu
    by_cases h0:L u=0
    · have H:=hL u hu h0
      rw [H]
      have HQ:=hHom (0:ℝ) u
      simp only [zero_smul,zero_pow (by norm_num:2≠0),zero_mul] at HQ
      simp [P,HQ]
    · let m:=‖L u‖
      have hm:0<m:=norm_pos_iff.mpr h0
      let v:=m⁻¹•u
      have hv:v∈V:=V.smul_mem _ hu
      have hM:‖L v‖=1:=by unfold v;rw [L.map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm),inv_mul_cancel₀ hm.ne']
      have hE:e≤Q v:=csInf_le hbdd ⟨v,hv,hM,rfl⟩
      rw [show Q v=m⁻¹^2*Q u from hHom _ _] at hE
      have hEM:=mul_le_mul_of_nonneg_right hE (sq_nonneg m)
      have hmId:m⁻¹^2*Q u*m^2=Q u:=by field_simp [hm.ne']
      rw [hmId] at hEM
      exact sub_nonneg.mpr hEM
  have hPdiff(u v:X)(hu:u∈V)(hv:v∈V):P (u-v)≤2*P u+2*P v:=by
    have H:=hPpara u v
    have H0:=hP0 (u+v) (V.add_mem hu hv)
    linarith only [H,H0]
  have hUnder(u:X)(hu:u∈V)(hM:‖L u‖=1)(hQ:Q u≤3*A/4):A/(4*B)≤(a u)^2:=by
    have HH:=hLo u hu
    rw [hM,one_pow,mul_one] at HH
    apply (div_le_iff₀ (by positivity:0<4*B)).2
    nlinarith only [HH,hQ]
  let ε:=fun n:ℕ=>(A/4)*(1/((n:ℝ)+1))
  have hε(n:ℕ):0<ε n:=by unfold ε;positivity
  have hεU(n:ℕ):ε n≤A/4:=by
    unfold ε
    simpa using (mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (show 1≤(n:ℝ)+1 by simp)) (by positivity:A/4≥0))
  have hEps:Tendsto ε atTop (𝓝 (0:ℝ)):=by
    have H:=tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (A/4)
    simpa [ε] using H
  have Hex(n:ℕ):∃u:X,u∈V ∧ ‖L u‖=1 ∧ Q u<e+ε n:=by
    obtain ⟨y,hy,hlt⟩:=exists_lt_of_csInf_lt hNE (show e<e+ε n by linarith only [hε n])
    obtain ⟨u,hu,hM,hQ⟩:=hy
    exact ⟨u,hu,hM,hQ ▸ hlt⟩
  choose u hu hMu hQu using Hex
  have hSa(n:ℕ):A/(4*B)≤(a (u n))^2:=hUnder (u n) (hu n) (hMu n) (by linarith only [hQu n,heU,hεU n])
  have hAN(n:ℕ):a (u n)≠0:=by
    intro H
    have HH:=hSa n
    rw [H,zero_pow (by norm_num:2≠0)] at HH
    exact (not_le_of_gt (by positivity:0<A/(4*B))) HH
  let v:=fun n:ℕ=>(a (u n))⁻¹•u n
  have hv(n:ℕ):v n∈V:=V.smul_mem _ (hu n)
  have hAv(n:ℕ):a (v n)=1:=by unfold v;rw [a.map_smul,smul_eq_mul,inv_mul_cancel₀ (hAN n)]
  have hBound(n:ℕ):0≤P (v n) ∧ P (v n)≤(4*B/A)*ε n:=by
    refine ⟨hP0 _ (hv n),?_⟩
    have hNu:0≤P (u n):=hP0 _ (hu n)
    have hQ:P (u n)≤ε n:=by unfold P;rw [hMu n,one_pow,mul_one];linarith only [hQu n]
    have hInv:((a (u n))⁻¹)^2≤4*B/A:=by
      rw [inv_pow]
      have H:=inv_le_inv₀ (sq_pos_of_ne_zero (hAN n)) (show 0<A/(4*B) by positivity)
      have HH:=H.mpr (hSa n)
      simpa [inv_div] using HH
    unfold v
    rw [hPh]
    exact mul_le_mul hInv hQ hNu (by positivity)
  have hPV:Tendsto (fun n:ℕ=>P (v n)) atTop (𝓝 0):=squeeze_zero (fun n=>(hBound n).1) (fun n=>(hBound n).2)
    (by have H:=hEps.const_mul (4*B/A); rw [mul_zero] at H; exact H)
  have hDist(n k:ℕ):C*‖v n-v k‖^2≤2*P (v n)+2*P (v k):=by
    have h0:a (v n-v k)=0:=by rw [a.map_sub,hAv,hAv,_root_.sub_self]
    have H:=hKer (v n-v k) (V.sub_mem (hv n) (hv k)) h0 e heU.le
    exact H.trans (hPdiff _ _ (hv n) (hv k))
  have hCau:CauchySeq v:=by
    rw [Metric.cauchySeq_iff]
    intro r hr
    have hSmall:0<C*r^2/8:=by positivity
    obtain ⟨N,hN⟩:=eventually_atTop.1 (hPV.eventually (gt_mem_nhds hSmall))
    refine ⟨N,fun m hm n hn=>?_⟩
    rw [dist_eq_norm]
    have HH:=hDist m n
    have Hm:=hN m hm
    have Hn:=hN n hn
    by_contra H
    have hR:=pow_le_pow_left₀ hr.le (le_of_not_gt H) 2
    have HP:=mul_le_mul_of_nonneg_left hR hC.le
    nlinarith only [HH,Hm,Hn,HP,mul_pos hC (sq_pos_of_pos hr)]
  obtain ⟨w,hT⟩:=cauchySeq_tendsto_of_complete hCau
  have hw:w∈V:=hClosed.mem_of_tendsto hT (Eventually.of_forall hv)
  have hAw:a w=1:=by
    have H:=a.continuous.continuousAt.tendsto.comp hT
    simp_rw [Function.comp_def,hAv] at H
    exact (tendsto_nhds_unique H tendsto_const_nhds)
  have hPw:P w=0:=tendsto_nhds_unique (hPc.continuousAt.tendsto.comp hT) hPV
  have hM:0<‖L w‖:=by
    have H:=ha w
    rw [hAw,abs_one] at H
    linarith
  let z:=(‖L w‖)⁻¹•w
  have hz:z∈V:=V.smul_mem _ hw
  have hMz:‖L z‖=1:=by unfold z;rw [L.map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hM),inv_mul_cancel₀ hM.ne']
  have hZ:P z=0:=by unfold z;rw [hPh,hPw,mul_zero]
  have hQz:Q z=e:=by unfold P at hZ;rw [hMz,one_pow,mul_one] at hZ;linarith
  have hAz:a z≠0:=by unfold z;rw [a.map_smul,smul_eq_mul,hAw,mul_one];exact inv_ne_zero hM.ne'
  refine ⟨z,hz,hMz,hQz,hAz,?_⟩
  intro y hy hMy hQy
  have hSaY:=hUnder y hy hMy (by linarith only [hQy,heU,hA])
  have hAy:a y≠0:=by
    intro H;rw [H,zero_pow (by norm_num:2≠0)] at hSaY
    exact (not_le_of_gt (by positivity:0<A/(4*B))) hSaY
  refine ⟨hAy,?_⟩
  let z' := (a z)⁻¹•z
  let y' := (a y)⁻¹•y
  have hz':z'∈V:=V.smul_mem _ hz
  have hy':y'∈V:=V.smul_mem _ hy
  have hAz':a z'=1:=by unfold z';rw [a.map_smul,smul_eq_mul,inv_mul_cancel₀ hAz]
  have hAy':a y'=1:=by unfold y';rw [a.map_smul,smul_eq_mul,inv_mul_cancel₀ hAy]
  have hPz':P z'=0:=by unfold z';rw [hPh,hZ,mul_zero]
  have hPy:P y=0:=by unfold P;rw [hMy,one_pow,mul_one,hQy,_root_.sub_self]
  have hPy':P y'=0:=by unfold y';rw [hPh,hPy,mul_zero]
  have h0:a (z'-y')=0:=by rw [a.map_sub,hAz',hAy',_root_.sub_self]
  have H:=hKer (z'-y') (V.sub_mem hz' hy') h0 e heU.le
  have HH:=hPdiff z' y' hz' hy'
  rw [hPz',hPy'] at HH
  change C*‖z'-y'‖^2≤P (z'-y') at H
  have H0:‖z'-y'‖^2≤0:=by
    apply nonpos_of_mul_nonpos_left _ hC
    linarith only [H,HH]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [H0,norm_nonneg (z'-y')]))

#print axioms london_variational_isolated_minimum
end
end LondonLower
