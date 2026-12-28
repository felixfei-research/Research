import RubinsteinDukeFiniteFourierAlgebra
open Finset
namespace RubinsteinDuke

def rdCoordinateFrequency:ℕ→ℕ→ℝ→List ℝ
 | 0,_,_=>[]
 | r+1,0,ω=>ω::List.replicate r 0
 | r+1,i+1,ω=>0::rdCoordinateFrequency r i ω

theorem rd_coordinate_frequency_length (r i:ℕ)(ω:ℝ):
    (rdCoordinateFrequency r i ω).length=r:=by
  induction r generalizing i with
  | zero=>rfl
  | succ r ih=>cases i <;> simp [rdCoordinateFrequency,ih]

theorem rd_coordinate_frequency_eval (r i:ℕ)(ω:ℝ)(xs:List ℝ)
    (hi:i<r)(hx:xs.length=r):
    rdIncrementFourierTest (rdCoordinateFrequency r i ω) xs=
      Complex.exp ((ω*xs.getD i 0:ℝ)*Complex.I):=by
  induction xs generalizing r i with
  | nil=>simp at hx;omega
  | cons x xs ih=>
    cases r with
    | zero=>simp at hx
    | succ r=>
      cases i with
      | zero=>simp [rdCoordinateFrequency,rdIncrementFourierTest,rd_fourier_test_zero_frequency r xs (by simpa using hx)]
      | succ i=>
        simp [rdCoordinateFrequency,rdIncrementFourierTest,ih r i (by omega) (by simpa using hx)]

theorem rd_coordinate_exp_representable (r i:ℕ)(ω:ℝ)(hi:i<r):
    RDFourierRepresentable r (fun xs=>Complex.exp ((ω*xs.getD i 0:ℝ)*Complex.I)):=by
  refine ⟨[(1,rdCoordinateFrequency r i ω)],?_,?_⟩
  · intro t ht;simp at ht;subst t;exact rd_coordinate_frequency_length _ _ _
  · intro xs hx
    simp [rdFourierSum,rd_coordinate_frequency_eval r i ω xs hi hx]

theorem rd_real_sin_exp_formula (y:ℝ):
    (Real.sin y:ℂ)=(-Complex.I/2)*(Complex.exp ((y:ℂ)*Complex.I)-Complex.exp ((-y:ℝ)*Complex.I)):=by
  rw [Complex.exp_mul_I,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin]
  have H: -Complex.I/2*(Complex.cos (y:ℂ)+Complex.sin (y:ℂ)*Complex.I-
    (Complex.cos (y:ℂ)+(-Complex.sin (y:ℂ))*Complex.I))=
    -Complex.sin (y:ℂ)*(Complex.I*Complex.I):=by ring
  rw [H,Complex.I_mul_I]
  ring

theorem rd_coordinate_sin_representable (r i:ℕ)(K:ℝ)(hi:i<r):
    RDFourierRepresentable r (fun xs=>(Real.sin (xs.getD i 0/K):ℂ)):=by
  have H:=rd_fourier_representable_mul r (fun _=>-Complex.I/2)
      (fun xs=>Complex.exp (((1/K)*xs.getD i 0:ℝ)*Complex.I)-
        Complex.exp (((-1/K)*xs.getD i 0:ℝ)*Complex.I))
      (rd_fourier_representable_const r (-Complex.I/2))
      (rd_fourier_representable_sub r _ _
        (rd_coordinate_exp_representable r i (1/K) hi)
        (rd_coordinate_exp_representable r i (-1/K) hi))
  convert H using 1
  funext xs
  rw [rd_real_sin_exp_formula]
  congr 2 <;> push_cast <;> ring

noncomputable def rdSineProbability (K x:ℝ):ℝ:=(1+Real.sin (x/K))/2

theorem rd_sine_probability_bounds (K x:ℝ):0≤rdSineProbability K x ∧ rdSineProbability K x≤1:=by
  unfold rdSineProbability
  constructor <;> linarith [Real.neg_one_le_sin (x/K),Real.sin_le_one (x/K)]

theorem rd_coordinate_sine_probability_representable (r i:ℕ)(K:ℝ)(hi:i<r):
    RDFourierRepresentable r (fun xs=>(rdSineProbability K (xs.getD i 0):ℂ)):=by
  have H:=rd_fourier_representable_mul r (fun _=>(1/2:ℂ))
    (fun xs=>1+(Real.sin (xs.getD i 0/K):ℂ))
    (rd_fourier_representable_const r _)
    (rd_fourier_representable_add r _ _ (rd_fourier_representable_const r 1)
      (rd_coordinate_sin_representable r i K hi))
  convert H using 1
  funext xs
  unfold rdSineProbability
  push_cast
  ring

theorem rd_bernoulli_count_fourier_representable (r N:ℕ)(p:List ℝ→ℝ)
    (hp:RDFourierRepresentable r (fun xs=>(p xs:ℂ)))(F:ℕ→List ℝ→ℝ)
    (hF:∀ j,RDFourierRepresentable r (fun xs=>(F j xs:ℂ))):
    RDFourierRepresentable r (fun xs=>(rdBernoulliCountExpectation (p xs) N (fun j=>F j xs):ℂ)):=by
  induction N generalizing F with
  | zero=>exact hF 0
  | succ N ih=>
    have H1:=ih F hF
    have H2:=ih (fun j=>F (j+1)) (fun j=>hF (j+1))
    have H:=rd_fourier_representable_add r _ _
      (rd_fourier_representable_mul r (fun xs=>1-(p xs:ℂ)) _
        (rd_fourier_representable_sub r _ _ (rd_fourier_representable_const r 1) hp) H1)
      (rd_fourier_representable_mul r _ _ hp H2)
    convert H using 1
    funext xs
    simp only [rdBernoulliCountExpectation,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]

theorem rd_tensor_bernstein_fourier_representable (r N:ℕ)(ps:List (List ℝ→ℝ))
    (hp:∀ p∈ps,RDFourierRepresentable r (fun xs=>(p xs:ℂ)))
    (f:List ℝ→ℝ):
    RDFourierRepresentable r (fun xs=>(rdTensorBernstein N (ps.map (fun p=>p xs)) f:ℂ)):=by
  induction ps generalizing f with
  | nil=>exact rd_fourier_representable_const r (f []:ℂ)
  | cons p ps ih=>
    have hP:=hp p List.mem_cons_self
    have hTail:∀ q∈ps,RDFourierRepresentable r (fun xs=>(q xs:ℂ)):=fun q hq=>hp q (List.mem_cons_of_mem _ hq)
    change RDFourierRepresentable r (fun xs=>(rdBernoulliCountExpectation (p xs) N
      (fun j=>rdTensorBernstein N (ps.map (fun q=>q xs)) (fun ys=>f (((j:ℝ)/(N:ℝ))::ys))):ℂ))
    exact rd_bernoulli_count_fourier_representable r N p hP _
      (fun j=>ih hTail (fun ys=>f (((j:ℝ)/(N:ℝ))::ys)))

theorem rd_list_map_getD_range (f:ℝ→ℝ)(xs:List ℝ):
    (List.range xs.length).map (fun i=>f (xs.getD i 0))=xs.map f:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.length_cons,List.range_succ_eq_map,List.map_cons,List.getD_cons_zero,List.map_map,Function.comp_def,List.getD_cons_succ,ih]

theorem rd_sine_tensor_bernstein_fourier_representable (r N:ℕ)(K:ℝ)(f:List ℝ→ℝ):
    RDFourierRepresentable r (fun xs=>(rdTensorBernstein N ((List.range r).map
      (fun i=>rdSineProbability K (xs.getD i 0))) f:ℂ)):=by
  let ps:List (List ℝ→ℝ):=(List.range r).map (fun i xs=>rdSineProbability K (xs.getD i 0))
  have H:=rd_tensor_bernstein_fourier_representable r N ps (by
    intro p hp
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hp
    exact rd_coordinate_sine_probability_representable r i K (List.mem_range.mp hi)) f
  simpa [ps,List.map_map,Function.comp_def] using H

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_coordinate_sin_representable
#print axioms RubinsteinDuke.rd_tensor_bernstein_fourier_representable
#print axioms RubinsteinDuke.rd_sine_tensor_bernstein_fourier_representable
