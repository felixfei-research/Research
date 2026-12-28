import RubinsteinDukeBernsteinMean
open Finset
namespace RubinsteinDuke

def rdUnitList (xs:List ℝ):Prop:=∀ x∈xs,0≤x ∧ x≤1

noncomputable def rdListDistance:List ℝ→List ℝ→ℝ
 | x::xs,y::ys=>|x-y|+rdListDistance xs ys
 | _,_=>0

theorem rd_list_distance_self (xs:List ℝ):rdListDistance xs xs=0:=by
  induction xs with
  | nil=>rfl
  | cons a as ih=>simp [rdListDistance,ih]

noncomputable def rdTensorBernstein (N:ℕ):List ℝ→(List ℝ→ℝ)→ℝ
 | [],f=>f []
 | p::ps,f=>rdBernoulliCountExpectation p N
      (fun j=>rdTensorBernstein N ps (fun ys=>f (((j:ℝ)/(N:ℝ))::ys)))

theorem rd_tensor_bernstein_range (N:ℕ)(hN:0<N)(ps:List ℝ)(hp:rdUnitList ps)
    (f:List ℝ→ℝ)(hf:∀ ys,ys.length=ps.length → rdUnitList ys → 0≤f ys ∧ f ys≤1):
    0≤rdTensorBernstein N ps f ∧ rdTensorBernstein N ps f≤1:=by
  induction ps generalizing f with
  | nil=>exact hf [] rfl (by simp [rdUnitList])
  | cons p ps ih=>
    have hp0:0≤p:=(hp p (List.mem_cons_self)).1
    have hp1:p≤1:=(hp p (List.mem_cons_self)).2
    have hps:rdUnitList ps:=fun x hx=>hp x (List.mem_cons_of_mem _ hx)
    have hN':0<(N:ℝ):=by exact_mod_cast hN
    let F:=fun j:ℕ=>rdTensorBernstein N ps (fun ys=>f (((j:ℝ)/(N:ℝ))::ys))
    have H:∀ j:ℕ,j≤N → 0≤F j ∧ F j≤1:=by
      intro j hj
      have hx:0≤(j:ℝ)/(N:ℝ):=by positivity
      have hx1:(j:ℝ)/(N:ℝ)≤1:=(div_le_one₀ hN').mpr (by exact_mod_cast hj)
      apply ih hps
      intro ys hy hu
      apply hf
      · simp [hy]
      · intro x hx'
        rcases List.mem_cons.mp hx' with h|h
        · subst x;exact ⟨hx,hx1⟩
        · exact hu x h
    have HL:=rd_bernoulli_count_mono_support p hp0 hp1 N (fun _=>0) F (fun j hj=>(H j hj).1)
    have HH:=rd_bernoulli_count_mono_support p hp0 hp1 N F (fun _=>1) (fun j hj=>(H j hj).2)
    rw [rd_bernoulli_count_constant] at HL HH
    exact ⟨HL,HH⟩

/-- Tensor-product Bernstein approximation by repeated finite Bernoulli
sampling, with a dimension-linear explicit Lipschitz error. -/
theorem rd_tensor_bernstein_lipschitz (N:ℕ)(hN:0<N)(ps:List ℝ)(hp:rdUnitList ps)
    (f:List ℝ→ℝ)(M δ:ℝ)(hM:0≤M)(hδ:0<δ)
    (hLip:∀ xs ys:List ℝ,xs.length=ps.length → ys.length=ps.length →
      rdUnitList xs → rdUnitList ys → |f xs-f ys|≤M*rdListDistance xs ys):
    |rdTensorBernstein N ps f-f ps|≤
      (ps.length:ℝ)*M*(δ+1/(4*δ*(N:ℝ))):=by
  induction ps generalizing f with
  | nil=>simp [rdTensorBernstein]
  | cons p ps ih=>
    have hp0:0≤p:=(hp p (List.mem_cons_self)).1
    have hp1:p≤1:=(hp p (List.mem_cons_self)).2
    have hps:rdUnitList ps:=fun x hx=>hp x (List.mem_cons_of_mem _ hx)
    have hN':0<(N:ℝ):=by exact_mod_cast hN
    let F:=fun j:ℕ=>rdTensorBernstein N ps (fun ys=>f (((j:ℝ)/(N:ℝ))::ys))
    let G:=fun j:ℕ=>f (((j:ℝ)/(N:ℝ))::ps)
    let e:=(ps.length:ℝ)*M*(δ+1/(4*δ*(N:ℝ)))
    have H:∀ j:ℕ,j≤N → |F j-G j|≤e:=by
      intro j hj
      let x:ℝ:=(j:ℝ)/(N:ℝ)
      have hx:0≤x:=by positivity
      have hx1:x≤1:=(div_le_one₀ hN').mpr (by exact_mod_cast hj)
      have hcons (ys:List ℝ)(hu:rdUnitList ys):rdUnitList (x::ys):=by
        intro z hz
        rcases List.mem_cons.mp hz with h|h
        · subst z;exact ⟨hx,hx1⟩
        · exact hu z h
      apply ih hps
      intro xs ys hxs hys hu hv
      have H:=hLip (x::xs) (x::ys) (by simp [hxs]) (by simp [hys]) (hcons xs hu) (hcons ys hv)
      simpa [rdListDistance] using H
    have H1:=rd_bernoulli_count_mono_support p hp0 hp1 N F (fun j=>G j+e)
      (fun j hj=>by have HH:=(abs_le.mp (H j hj)).2;linarith)
    have H2:=rd_bernoulli_count_mono_support p hp0 hp1 N G (fun j=>F j+e)
      (fun j hj=>by have HH:=(abs_le.mp (H j hj)).1;linarith)
    simp_rw [rd_bernoulli_count_add,rd_bernoulli_count_constant] at H1 H2
    have Hdiff:|rdBernoulliCountExpectation p N F-rdBernoulliCountExpectation p N G|≤e:=by
      rw [abs_le];constructor <;> linarith
    have Hscalar:=rd_bernstein_scalar_error p M δ hp0 hp1 hM hδ N hN (fun x=>f (x::ps))
      (fun x y hx hx1 hy hy1=>by
        have hxU:rdUnitList (x::ps):=by
          intro z hz;rcases List.mem_cons.mp hz with h|h
          · subst z;exact ⟨hx,hx1⟩
          · exact hps z h
        have hyU:rdUnitList (y::ps):=by
          intro z hz;rcases List.mem_cons.mp hz with h|h
          · subst z;exact ⟨hy,hy1⟩
          · exact hps z h
        simpa [rdListDistance,rd_list_distance_self] using hLip (x::ps) (y::ps) rfl rfl hxU hyU)
    change |rdBernoulliCountExpectation p N F-f (p::ps)|≤_
    rw [show rdBernoulliCountExpectation p N F-f (p::ps)=
      (rdBernoulliCountExpectation p N F-rdBernoulliCountExpectation p N G)+
      (rdBernoulliCountExpectation p N G-f (p::ps)) by ring]
    have HH:|rdBernoulliCountExpectation p N G-f (p::ps)|≤M*(δ+1/(4*δ*(N:ℝ))):=by
      have Hvar:p*(1-p)≤1:=by nlinarith [sq_nonneg p,hp,hp1]
      exact Hscalar.trans (mul_le_mul_of_nonneg_left (add_le_add_left
        (div_le_div_of_nonneg_right Hvar (by positivity)) _) hM)
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add Hdiff HH).trans_eq ?_
    dsimp [e];push_cast;ring

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_tensor_bernstein_range
#print axioms RubinsteinDuke.rd_tensor_bernstein_lipschitz
