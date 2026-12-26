import ChasmanActualInteriorProfile

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 1000000

def radialB (ρ:ℝ→ℝ) (r:ℝ):ℝ:=ρ r/r
def radialQ (ρ A:ℝ→ℝ) (r:ℝ):ℝ:=(radialB ρ r-A r)/r
def radialQd (ρ A P:ℝ→ℝ) (r:ℝ):ℝ:= -(P r+2*radialQ ρ A r)/r

lemma actual_radial_B_derivative {ρ A:ℝ→ℝ} {r:ℝ} (hr:0<r) (h:HasDerivAt ρ (A r) r):
    HasDerivAt (radialB ρ) (-radialQ ρ A r) r := by
  have H:=h.div (hasDerivAt_id r) hr.ne'
  convert H using 1
  · simp only [radialB,radialQ,id_eq]
    field_simp [hr.ne'] <;> ring

lemma actual_radial_Q_derivative {ρ A P:ℝ→ℝ} {r:ℝ} (hr:0<r)
    (hρ:HasDerivAt ρ (A r) r) (hA:HasDerivAt A (P r) r):
    HasDerivAt (radialQ ρ A) (radialQd ρ A P r) r := by
  have H:=((actual_radial_B_derivative hr hρ).sub hA).div (hasDerivAt_id r) hr.ne'
  convert H using 1
  · simp only [radialQd,radialQ,radialB,id_eq,Pi.sub_apply]
    field_simp [hr.ne'] <;> ring

lemma actual_radial_profile_positive_gradient {Jd:ℝ→ℝ}
    (hc:ContinuousOn Jd (Icc (0:ℝ) 1)) (h0:0<Jd 0)
    (hno:∀ r∈Icc (0:ℝ) 1,Jd r≠0) :
    ∀ r∈Icc (0:ℝ) 1,0<Jd r := by
  intro r hr
  by_contra! hn
  have H:=intermediate_value_Icc' hr.1 (hc.mono (Icc_subset_Icc_right hr.2))
    (show (0:ℝ)∈Icc (Jd r) (Jd 0) from ⟨hn,h0.le⟩)
  obtain ⟨u,hu,hU⟩:=H
  exact hno u ⟨hu.1,hu.2.trans hr.2⟩ hU

lemma actual_modified_series_positive {β z:ℝ} (hβ:0≤β) (hz:0<z)
    (hS:Summable (actualBesselTerm β z)) :
    0< ∑' n,actualBesselTerm β z n :=
  hS.tsum_pos (fun n=>(actual_bessel_term_positive hβ hz n).le) 0
    (actual_bessel_term_positive hβ hz 0)

lemma actual_modified_derivative_series_positive {β z:ℝ} (hβ:0≤β) (hz:0<z)
    (hS:Summable (fun n:ℕ=> (2*(n:ℝ)+1)*actualBesselTerm β z n)) :
    0< ∑' n:ℕ,(2*(n:ℝ)+1)*actualBesselTerm β z n := by
  apply hS.tsum_pos (fun n=>mul_nonneg (by positivity) (actual_bessel_term_positive hβ hz n).le) 0
  simp [actualBesselTerm]

/-- The named classical Bessel series and regular degree-one ODE data.
The ordinary first-Neumann no-zero condition is after the independently
proved frequency bound. Semantics are actual j1(a r), i1(b r), their
spatial derivatives, normal and shear boundary moments; no positivity
of q or interior density order is supplied. -/
structure ActualRegularBesselMode (d:ℕ) (s τ c CJ CI:ℝ) where
  J : ℝ→ℝ
  Jd : ℝ→ℝ
  Jdd : ℝ→ℝ
  I : ℝ→ℝ
  Id : ℝ→ℝ
  Idd : ℝ→ℝ
  Jder : ∀ r∈Icc (0:ℝ) 1,HasDerivAt J (Jd r) r
  Jdder : ∀ r∈Icc (0:ℝ) 1,HasDerivAt Jd (Jdd r) r
  Ider : ∀ r∈Icc (0:ℝ) 1,HasDerivAt I (Id r) r
  Idder : ∀ r∈Icc (0:ℝ) 1,HasDerivAt Id (Idd r) r
  Jd0 : 0<Jd 0
  JdNoZero : ∀ r∈Icc (0:ℝ) 1,Jd r≠0
  Jseries : ∀ r∈Ioc (0:ℝ) 1,
    J r=CJ*r*actualAlternating (actualBesselTerm ((d:ℝ)/2) (s*r^2))
  Jqseries : ∀ r∈Ioc (0:ℝ) 1,
    radialQ J Jd r=((CJ*s/((d:ℝ)+2))*r^2*
      actualAlternating (actualBesselTerm ((d:ℝ)/2+1) (s*r^2)))/r
  Iseries : ∀ r∈Ioc (0:ℝ) 1,
    I r=CI*r*(∑' n,actualBesselTerm ((d:ℝ)/2) ((s+τ)*r^2) n)
  Idseries : ∀ r∈Ioc (0:ℝ) 1,
    Id r=CI*(∑' n:ℕ,(2*(n:ℝ)+1)*actualBesselTerm ((d:ℝ)/2) ((s+τ)*r^2) n)
  Iqseries : ∀ r∈Ioc (0:ℝ) 1,
    radialQ I Id r= -((CI*(s+τ)/((d:ℝ)+2))*r^2*
      (∑' n,actualBesselTerm ((d:ℝ)/2+1) ((s+τ)*r^2) n))/r
  Isum : ∀ r∈Ioc (0:ℝ) 1,Summable (actualBesselTerm ((d:ℝ)/2) ((s+τ)*r^2))
  Idsum : ∀ r∈Ioc (0:ℝ) 1,Summable (fun n:ℕ=>(2*(n:ℝ)+1)*actualBesselTerm ((d:ℝ)/2) ((s+τ)*r^2) n)
  Iqsum : ∀ r∈Ioc (0:ℝ) 1,Summable (actualBesselTerm ((d:ℝ)/2+1) ((s+τ)*r^2))
  JODE : ∀ r∈Ioc (0:ℝ) 1,Jdd r=((d:ℝ)-1)*radialQ J Jd r-s*J r
  IODE : ∀ r∈Ioc (0:ℝ) 1,Idd r=((d:ℝ)-1)*radialQ I Id r+(s+τ)*I r
  Jqcont : ContinuousOn (radialQ J Jd) (Icc (0:ℝ) 1)
  Iqcont : ContinuousOn (radialQ I Id) (Icc (0:ℝ) 1)
  JmomentSeries : Jdd 1-c*radialQ J Jd 1=
    -CJ*actualAlternating (actualBoundaryTerm d s c)
  ImomentSeries : Idd 1-c*radialQ I Id 1=
    CI*(∑' n,actualBoundaryTerm d (s+τ) c n)
  ImomentSum : Summable (actualBoundaryTerm d (s+τ) c)
  J3 : ℝ
  I3 : ℝ
  J3pos : 0<J3
  I3pos : 0<I3
  Jrec : radialQ J Jd 1/(s*J 1)=(1+J3/J 1)/((d:ℝ)+2)
  Irec : (-radialQ I Id 1)/((s+τ)*I 1)=(1-I3/I 1)/((d:ℝ)+2)

namespace ActualRegularBesselMode

variable {d:ℕ} {s τ c CJ CI:ℝ} (M:ActualRegularBesselMode d s τ c CJ CI)

def MJ:ℝ:=M.Jdd 1-c*radialQ M.J M.Jd 1
def MI:ℝ:=M.Idd 1-c*radialQ M.I M.Id 1
def γ:ℝ:= -M.MJ/M.MI
def ρ(r:ℝ):ℝ:=M.J r+M.γ*M.I r
def A(r:ℝ):ℝ:=M.Jd r+M.γ*M.Id r
def P(r:ℝ):ℝ:=M.Jdd r+M.γ*M.Idd r
def h(r:ℝ):ℝ:=s*M.J r-(s+τ)*M.γ*M.I r
def B:ℝ→ℝ:=radialB M.ρ
def q:ℝ→ℝ:=radialQ M.ρ M.A
def qd:ℝ→ℝ:=radialQd M.ρ M.A M.P

lemma actual_JI_signs (hd:2≤d) (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2) (hCJ:0<CJ) (hCI:0<CI)
    {r:ℝ} (hr:r∈Ioc (0:ℝ) 1) :
    0<M.J r ∧ 0<M.Jd r ∧ 0<M.I r ∧ 0<M.Id r ∧
    0<radialQ M.J M.Jd r ∧ radialQ M.I M.Id r<0 := by
  have hsr : 0<s*r^2 := mul_pos hs (sq_pos_of_pos hr.1)
  have hsrD:s*r^2<(d:ℝ)+2:=by
    have hrq:r^2≤1:=by nlinarith [mul_nonneg hr.1.le (sub_nonneg.mpr hr.2)]
    exact (mul_le_of_le_one_right hs.le hrq).trans_lt hsD
  have hJ:=actual_normalized_bessel_positive (β:=(d:ℝ)/2) (by positivity) hsr
    (show s*r^2≤4*((d:ℝ)/2+1) by linarith)
  have hJq:=actual_normalized_bessel_positive (β:=(d:ℝ)/2+1) (by positivity) hsr
    (show s*r^2≤4*((d:ℝ)/2+1+1) by linarith)
  have hJdc:ContinuousOn M.Jd (Icc (0:ℝ) 1):=fun x hx=>(M.Jdder x hx).continuousAt.continuousWithinAt
  have hJdp:=actual_radial_profile_positive_gradient hJdc M.Jd0 M.JdNoZero r ⟨hr.1.le,hr.2⟩
  have hIz:0<(s+τ)*r^2:=mul_pos (add_pos hs hτ) (sq_pos_of_pos hr.1)
  have hI:=actual_modified_series_positive (β:=(d:ℝ)/2) (by positivity) hIz (M.Isum r hr)
  have hId:=actual_modified_derivative_series_positive (β:=(d:ℝ)/2) (by positivity) hIz (M.Idsum r hr)
  have hIq:=actual_modified_series_positive (β:=(d:ℝ)/2+1) (by positivity) hIz (M.Iqsum r hr)
  refine ⟨?_,hJdp,?_,?_,?_,?_⟩
  · rw [M.Jseries r hr];exact mul_pos (mul_pos hCJ hr.1) hJ
  · rw [M.Iseries r hr];exact mul_pos (mul_pos hCI hr.1) hI
  · rw [M.Idseries r hr];exact mul_pos hCI hId
  · rw [M.Jqseries r hr]
    exact div_pos (mul_pos (mul_pos (div_pos (mul_pos hCJ hs) (by positivity)) (sq_pos_of_pos hr.1)) hJq) hr.1
  · rw [M.Iqseries r hr]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (mul_pos
      (div_pos (mul_pos hCI (add_pos hs hτ)) (by positivity)) (sq_pos_of_pos hr.1)) hIq)) hr.1

lemma actual_moment_signs (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2) (hc:-1<c) (hCJ:0<CJ) (hCI:0<CI):
    M.MJ<0 ∧ 0<M.MI ∧ 0<M.γ := by
  have hJ:M.MJ<0:=by unfold MJ;rw [M.JmomentSeries];exact actual_J_boundary_moment_negative hs hsD hc hCJ
  have hI:0<M.MI:=by unfold MI;rw [M.ImomentSeries];exact actual_I_boundary_moment_positive (add_pos hs hτ) hc hCI M.ImomentSum
  exact ⟨hJ,hI,div_pos (neg_pos.mpr hJ) hI⟩

lemma actual_profile_derivatives {r:ℝ} (hr:r∈Icc (0:ℝ) 1):
    HasDerivAt M.ρ (M.A r) r ∧ HasDerivAt M.A (M.P r) r := by
  exact ⟨(M.Jder r hr).add ((M.Ider r hr).const_mul M.γ),
    (M.Jdder r hr).add ((M.Idder r hr).const_mul M.γ)⟩

lemma actual_q_split (r:ℝ):M.q r=radialQ M.J M.Jd r+M.γ*radialQ M.I M.Id r := by
  unfold q radialQ radialB ρ A
  ring

lemma actual_profile_ODE {r:ℝ} (hr:r∈Ioc (0:ℝ) 1):
    M.P r=((d:ℝ)-1)*M.q r-M.h r := by
  unfold P h
  rw [M.JODE r hr,M.IODE r hr,actual_q_split]
  ring

lemma actual_profile_boundary_moment (hMI:0<M.MI):M.P 1=c*M.q 1 := by
  unfold P
  rw [actual_q_split]
  have h: M.MJ+M.γ*M.MI=0:=by unfold γ;field_simp [hMI.ne'];ring
  unfold MJ MI at h
  nlinarith only [h]

/-- The principal interior density ordering for the actual Bessel mixture,
not assumed derivative signs, q positivity, or the quantitative ratio. -/
theorem actual_profile_interior_density_order (hd:2≤d) (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2)
    (hc:-1<c) (hc':c<(d:ℝ)-1) (hCJ:0<CJ) (hCI:0<CI)
    {ω:ℝ} (hω:ω=s*(s+τ)) (haff:ω≤τ*((d:ℝ)+2))
    {r:ℝ} (hr:0<r) (hr1:r<1):
    density ((d:ℝ)-1) c τ ω (M.ρ 1) (M.A 1) (M.B 1) (M.q 1) (M.P 1) <
      density ((d:ℝ)-1) c τ ω (M.ρ r) (M.A r) (M.B r) (M.q r) (M.P r) := by
  have ⟨hMJ,hMI,hγ⟩:=M.actual_moment_signs hs hτ hsD hc hCJ hCI
  have hbd:=M.actual_profile_boundary_moment hMI
  have hsign(t:ℝ)(ht:t∈Ioc (0:ℝ) 1):=M.actual_JI_signs hd hs hτ hsD hCJ hCI ht
  have hb1:=hsign 1 (by norm_num)
  have h1:0<M.h 1:=by
    unfold h
    apply actual_boundary_h_positive (D:=(d:ℝ)+2) (qJ:=radialQ M.J M.Jd 1)
      (qI:=radialQ M.I M.Id 1) (C:=(d:ℝ)-1-c) (MI:=M.MI) (MJ:=M.MJ) (J3:=M.J3) (I3:=M.I3)
      (by positivity) hs (add_pos hs hτ) hb1.1 hb1.2.2.1 (by linarith) hMI M.J3pos M.I3pos M.Jrec M.Irec
    · unfold MJ;rw [M.JODE 1 (by norm_num)];ring
    · unfold MI;rw [M.IODE 1 (by norm_num)];ring
    · rfl
  have hhder(t:ℝ)(ht:t∈Ioc (0:ℝ) 1):
      HasDerivAt (fun x=>M.h x/x) (-s*radialQ M.J M.Jd t+(s+τ)*M.γ*radialQ M.I M.Id t) t:=by
    have hJ:=actual_radial_B_derivative ht.1 (M.Jder t ⟨ht.1.le,ht.2⟩)
    have hI:=actual_radial_B_derivative ht.1 (M.Ider t ⟨ht.1.le,ht.2⟩)
    have H:=(hJ.const_mul s).sub (hI.const_mul ((s+τ)*M.γ))
    convert H using 1
    · funext x;unfold h radialB;simp only [Pi.sub_apply];ring
    · ring
  have hmono:AntitoneOn (fun x=>M.h x/x) (Ioc (0:ℝ) 1):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    · intro t ht;exact (hhder t ht).continuousAt.continuousWithinAt
    · intro t ht;exact (hhder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht':t∈Ioc (0:ℝ) 1:=interior_subset ht
      rw [(hhder t ht').deriv]
      have H:=hsign t ht'
      have H1:=mul_nonneg hs.le H.2.2.2.2.1.le
      have H2:=mul_nonpos_of_nonneg_of_nonpos (show 0≤(s+τ)*M.γ by positivity) H.2.2.2.2.2.le
      linarith
  have hpos:=actual_h_positive_from_ratio h1 hmono
  have hqc:ContinuousOn M.q (Icc (0:ℝ) 1):=by
    have E:M.q=(fun x=>radialQ M.J M.Jd x+M.γ*radialQ M.I M.Id x):=funext M.actual_q_split
    rw [E]
    exact M.Jqcont.add (continuousOn_const.mul M.Iqcont)
  have hhc:ContinuousOn M.h (Icc (0:ℝ) 1):=by
    have HJ:ContinuousOn M.J (Icc (0:ℝ) 1):=fun x hx=>(M.Jder x hx).continuousAt.continuousWithinAt
    have HI:ContinuousOn M.I (Icc (0:ℝ) 1):=fun x hx=>(M.Ider x hx).continuousAt.continuousWithinAt
    unfold h;exact (continuousOn_const.mul HJ).sub (continuousOn_const.mul HI)
  have hqder(t:ℝ)(ht:t∈Ioc (0:ℝ) 1):HasDerivAt M.q (M.qd t) t:=
    actual_radial_Q_derivative ht.1 (M.actual_profile_derivatives ⟨ht.1.le,ht.2⟩).1
      (M.actual_profile_derivatives ⟨ht.1.le,ht.2⟩).2
  have hODE(t:ℝ)(ht:t∈Ioc (0:ℝ) 1):t*M.qd t=M.h t-((d:ℝ)+1)*M.q t:=by
    have H:=M.actual_profile_ODE ht
    unfold qd radialQd
    change t*(-(M.P t+2*M.q t)/t)=_
    field_simp [ht.1.ne']
    linarith only [H]
  have hBudget:=actual_ball_parameter_budget hd hτ hs hω haff
  have hm : 1≤(d:ℝ)-1:=by
    have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
    linarith
  have hBudget':s/((d:ℝ)-1+3-s)≤τ/s:=by
    rw [show (d:ℝ)-1+3-s=(d:ℝ)+2-s by ring]
    exact hBudget.2
  apply interior_density_gt_boundary hr hr1 hm hc hc' hs (by linarith) hτ hBudget' hω hbd
  intro t ht
  have H:=hsign t ht
  have ⟨hqpos,hqdot⟩:=actual_q_sign_and_derivative_bound hd hqc hhc
    (fun x hx=>hqder x ⟨hx.1,hx.2.le⟩) hODE h1 hmono ht.1 ht.2
  have hDer:=M.actual_profile_derivatives ⟨ht.1.le,ht.2⟩
  have hApos:0<M.A t:=by unfold A;exact add_pos H.2.1 (mul_pos hγ H.2.2.2.1)
  have hBpos:0<M.B t:=by unfold B radialB ρ;exact div_pos (add_pos H.1 (mul_pos hγ H.2.2.1)) ht.1
  have hρt:M.ρ t=t*M.B t:=by unfold B radialB;field_simp [ht.1.ne']
  have hAB:M.A t=M.B t-t*M.q t:=by unfold q radialQ B;field_simp [ht.1.ne'];ring
  have hp:M.P t<((d:ℝ)-1)*M.q t:=by rw [M.actual_profile_ODE ht];linarith [hpos t ht]
  have hqU:M.q t≤((CJ*s/((d:ℝ)+2))*t^2*
      actualAlternating (actualBesselTerm ((d:ℝ)/2+1) (s*t^2)))/t:=by
    rw [M.actual_q_split,M.Jqseries t ht]
    have H':M.γ*radialQ M.I M.Id t≤0:=mul_nonpos_of_nonneg_of_nonpos hγ.le H.2.2.2.2.2.le
    linarith
  have hBLower:M.J t/t≤M.B t:=by
    unfold B radialB ρ
    apply div_le_div_of_nonneg_right _ ht.1.le
    exact le_add_of_nonneg_right (mul_nonneg hγ.le H.2.2.1.le)
  have hRatio:=actual_x_ratio_bound hd hs hsD ht.1 ht.2 hCJ (M.Jseries t ht)
    (J2:=(CJ*s/((d:ℝ)+2))*t^2*actualAlternating (actualBesselTerm ((d:ℝ)/2+1) (s*t^2))) rfl
    hBLower hqU hqpos.le
  refine ⟨hDer.1,hDer.2,actual_radial_B_derivative ht.1 hDer.1,hqder t ht,
    hρt,hApos,hBpos,hqpos,hAB,hp,rfl,hqdot,?_⟩
  convert hRatio using 1 <;> ring

#print axioms actual_radial_B_derivative
#print axioms actual_radial_Q_derivative
#print axioms actual_radial_profile_positive_gradient
#print axioms ActualRegularBesselMode.actual_JI_signs
#print axioms ActualRegularBesselMode.actual_moment_signs
#print axioms ActualRegularBesselMode.actual_profile_boundary_moment
#print axioms ActualRegularBesselMode.actual_profile_interior_density_order
end ActualRegularBesselMode
end
end ChasmanFreePlate
