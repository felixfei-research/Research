import RubinsteinDukeSineBernsteinFourier
namespace RubinsteinDuke

theorem rd_sin_cubic_error (y:ℝ)(h:|y|≤1):|Real.sin y-y|≤|y|^3:=by
  have H:=rd_imaginary_exp_third_remainder y h
  have E:=Complex.abs_im_le_norm (Complex.exp ((y:ℂ)*Complex.I)-(1+(y:ℂ)*Complex.I-(y:ℂ)^2/2))
  have He: (Complex.exp ((y:ℂ)*Complex.I)-(1+(y:ℂ)*Complex.I-(y:ℂ)^2/2)).im=Real.sin y-y:=by
    rw [Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im,Complex.sin_ofReal_re,pow_two,Complex.mul_im]
  rw [He] at E
  exact E.trans H

theorem rd_affine_list_distance (K:ℝ)(hK:0≤K)(xs ys:List ℝ)(h:xs.length=ys.length):
    rdListDistance (xs.map (fun x=>K*(2*x-1))) (ys.map (fun x=>K*(2*x-1)))=
      2*K*rdListDistance xs ys:=by
  induction xs generalizing ys with
  | nil=>cases ys <;> simp_all [rdListDistance]
  | cons x xs ih=>
    cases ys with
    | nil=>simp at h
    | cons y ys=>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [List.map_cons,rdListDistance,ih ys h]
      rw [show K*(2*x-1)-K*(2*y-1)=2*K*(x-y) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤2*K)]
      ring

theorem rd_sine_compression_error (K R x:ℝ)(hK:0<K)(hR:0≤R)(hRK:R≤K)(hx:|x|≤R):
    |K*Real.sin (x/K)-x|≤R^3/K^2:=by
  have hy:|x/K|≤1:=by rw [abs_div,abs_of_pos hK];exact (div_le_one₀ hK).mpr (hx.trans hRK)
  have H:=rd_sin_cubic_error (x/K) hy
  rw [show K*Real.sin (x/K)-x=K*(Real.sin (x/K)-x/K) by field_simp,abs_mul,abs_of_pos hK]
  have H1:=mul_le_mul_of_nonneg_left H (le_of_lt hK)
  have H2:|x/K|≤R/K:=by rw [abs_div,abs_of_pos hK];exact div_le_div_of_nonneg_right hx (le_of_lt hK)
  refine H1.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) H2 3) (le_of_lt hK)).trans_eq ?_)
  field_simp

theorem rd_sine_compressed_list_error (K R:ℝ)(hK:0<K)(hR:0≤R)(hRK:R≤K)(xs:List ℝ)
    (hx:∀ x∈xs,|x|≤R):
    rdListDistance (xs.map (fun x=>K*Real.sin (x/K))) xs≤(xs.length:ℝ)*(R^3/K^2):=by
  induction xs with
  | nil=>simp [rdListDistance]
  | cons x xs ih=>
    simp only [List.map_cons,rdListDistance,List.length_cons,Nat.cast_add,Nat.cast_one]
    have H:=rd_sine_compression_error K R x hK hR hRK (hx x List.mem_cons_self)
    have H2:=ih (fun y hy=>hx y (List.mem_cons_of_mem _ hy))
    linarith

noncomputable def rdSineBernsteinApprox (r N:ℕ)(K:ℝ)(f:List ℝ→ℝ)(xs:List ℝ):ℝ:=
  rdTensorBernstein N ((List.range r).map (fun i=>rdSineProbability K (xs.getD i 0)))
    (fun ys=>f (ys.map (fun y=>K*(2*y-1))))

theorem rd_sine_bernstein_fourier (r N:ℕ)(K:ℝ)(f:List ℝ→ℝ):
    RDFourierRepresentable r (fun xs=>(rdSineBernsteinApprox r N K f xs:ℂ)):=
  rd_sine_tensor_bernstein_fourier_representable r N K _

theorem rd_sine_bernstein_range (r N:ℕ)(hN:0<N)(K:ℝ)(f:List ℝ→ℝ)
    (hf:∀ ys,ys.length=r→0≤f ys ∧ f ys≤1)(xs:List ℝ):
    0≤rdSineBernsteinApprox r N K f xs ∧ rdSineBernsteinApprox r N K f xs≤1:=by
  unfold rdSineBernsteinApprox
  apply rd_tensor_bernstein_range N hN
  · intro p hp
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hp
    exact rd_sine_probability_bounds K _
  · intro ys hy hu
    apply hf
    simpa using hy

theorem rd_sine_bernstein_compact_error (r N:ℕ)(hN:0<N)(K R M δ:ℝ)
    (hK:0<K)(hR:0≤R)(hRK:R≤K)(hM:0≤M)(hδ:0<δ)
    (f:List ℝ→ℝ)(hLip:∀ xs ys:List ℝ,xs.length=r→ys.length=r→|f xs-f ys|≤M*rdListDistance xs ys)
    (xs:List ℝ)(hxs:xs.length=r)(hx:∀ x∈xs,|x|≤R):
    |rdSineBernsteinApprox r N K f xs-f xs|≤
      (r:ℝ)*(2*K*M)*(δ+1/(4*δ*(N:ℝ)))+(r:ℝ)*M*(R^3/K^2):=by
  let ps:=xs.map (rdSineProbability K)
  have hps:ps.length=r:=by simp [ps,hxs]
  have hp:rdUnitList ps:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hp
    exact rd_sine_probability_bounds K x
  let F:=fun ys:List ℝ=>f (ys.map (fun y=>K*(2*y-1)))
  have HL:∀ as bs:List ℝ,as.length=ps.length→bs.length=ps.length → rdUnitList as → rdUnitList bs→
       |F as-F bs|≤(2*K*M)*rdListDistance as bs:=by
    intro as bs ha hb _ _
    have H:=hLip (as.map (fun y=>K*(2*y-1))) (bs.map (fun y=>K*(2*y-1)))
      (by simpa [ha,hps]) (by simpa [hb,hps])
    rw [rd_affine_list_distance K (le_of_lt hK) as bs (ha.trans hb.symm)] at H
    dsimp [F]
    convert H using 1 <;> ring
  have H1:=rd_tensor_bernstein_lipschitz N hN ps hp F (2*K*M) δ (by positivity) hδ HL
  rw [hps] at H1
  have H2: F ps=f (xs.map (fun x=>K*Real.sin (x/K))) :=by
    dsimp [F,ps];rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    unfold Function.comp rdSineProbability
    ring
  have H3:=hLip (xs.map (fun x=>K*Real.sin (x/K))) xs (by simp [hxs]) hxs
  have H4:=mul_le_mul_of_nonneg_left (rd_sine_compressed_list_error K R hK hR hRK xs hx) hM
  rw [hxs] at H4
  have HE:rdSineBernsteinApprox r N K f xs=rdTensorBernstein N ps F:=by
    unfold rdSineBernsteinApprox
    rw [←hxs,rd_list_map_getD_range]
  rw [HE,show rdTensorBernstein N ps F-f xs=(rdTensorBernstein N ps F-F ps)+(F ps-f xs) by ring]
  refine (abs_add_le _ _).trans (add_le_add H1 ?_)
  rw [H2]
  exact H3.trans (H4.trans_eq (by ring))
end RubinsteinDuke
#print axioms RubinsteinDuke.rd_sine_bernstein_fourier
#print axioms RubinsteinDuke.rd_sine_bernstein_range
#print axioms RubinsteinDuke.rd_sine_bernstein_compact_error
