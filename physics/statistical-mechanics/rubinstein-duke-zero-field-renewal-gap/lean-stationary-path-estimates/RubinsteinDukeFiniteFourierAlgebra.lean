import RubinsteinDukeBernsteinTensor
open Finset
namespace RubinsteinDuke

abbrev RDFourierTerm:=ℂ×List ℝ

noncomputable def rdFourierSum (P:List RDFourierTerm)(xs:List ℝ):ℂ:=
    (P.map (fun t=>t.1*rdIncrementFourierTest t.2 xs)).sum

def RDFourierRepresentable (r:ℕ)(F:List ℝ→ℂ):Prop:=
    ∃ P:List RDFourierTerm,(∀ t∈P,t.2.length=r) ∧ ∀ xs:List ℝ,xs.length=r → F xs=rdFourierSum P xs

theorem rd_fourier_test_zero_frequency (r:ℕ)(xs:List ℝ)(h:xs.length=r):
    rdIncrementFourierTest (List.replicate r 0) xs=1:=by
  induction xs generalizing r with
  | nil=>simp [rdIncrementFourierTest]
  | cons x xs ih=>
    cases r with
    | zero=>simp at h
    | succ r=>simp [List.replicate_succ,rdIncrementFourierTest,ih r (by simpa using h)]

theorem rd_fourier_test_product (r:ℕ)(θs φs xs:List ℝ)
    (hθ:θs.length=r)(hφ:φs.length=r)(hx:xs.length=r):
    rdIncrementFourierTest θs xs*rdIncrementFourierTest φs xs=
      rdIncrementFourierTest (List.zipWith (·+·) θs φs) xs:=by
  induction xs generalizing r θs φs with
  | nil=>simp [rdIncrementFourierTest]
  | cons x xs ih=>
    cases r with
    | zero=>simp at hx
    | succ r=>
      cases θs with
      | nil=>simp at hθ
      | cons θ θs=>
        cases φs with
        | nil=>simp at hφ
        | cons φ φs=>
          simp only [rdIncrementFourierTest,List.zipWith_cons_cons]
          have H:=ih r θs φs (by simpa using hθ) (by simpa using hφ) (by simpa using hx)
          rw [show Complex.exp ((θ*x:ℝ)*Complex.I)*rdIncrementFourierTest θs xs*
            (Complex.exp ((φ*x:ℝ)*Complex.I)*rdIncrementFourierTest φs xs)=
            (Complex.exp ((θ*x:ℝ)*Complex.I)*Complex.exp ((φ*x:ℝ)*Complex.I))*
            (rdIncrementFourierTest θs xs*rdIncrementFourierTest φs xs) by ring,
            H,←Complex.exp_add]
          congr 2
          push_cast
          ring

theorem rd_fourier_representable_const (r:ℕ)(c:ℂ):RDFourierRepresentable r (fun _=>c):=by
  refine ⟨[(c,List.replicate r 0)],?_,?_⟩
  · intro t ht;simp at ht;subst t;simp
  · intro xs hx;simp [rdFourierSum,rd_fourier_test_zero_frequency r xs hx]

theorem rd_fourier_representable_char (r:ℕ)(θs:List ℝ)(h:θs.length=r):
    RDFourierRepresentable r (rdIncrementFourierTest θs):=by
  refine ⟨[(1,θs)],?_,?_⟩
  · intro t ht;simp at ht;subst t;exact h
  · intro xs hx;simp [rdFourierSum]

theorem rd_fourier_sum_append (P Q:List RDFourierTerm)(xs:List ℝ):
    rdFourierSum (P++Q) xs=rdFourierSum P xs+rdFourierSum Q xs:=by
  simp [rdFourierSum,List.sum_append]

theorem rd_fourier_representable_add (r:ℕ)(F G:List ℝ→ℂ)
    (hF:RDFourierRepresentable r F)(hG:RDFourierRepresentable r G):
    RDFourierRepresentable r (fun xs=>F xs+G xs):=by
  obtain ⟨P,hP,HP⟩:=hF
  obtain ⟨Q,hQ,HQ⟩:=hG
  refine ⟨P++Q,?_,?_⟩
  · intro t ht;rcases List.mem_append.mp ht with h|h
    · exact hP t h
    · exact hQ t h
  · intro xs hx;dsimp only;rw [HP xs hx,HQ xs hx,rd_fourier_sum_append]

noncomputable def rdFourierTermProduct (t u:RDFourierTerm):RDFourierTerm:=
    (t.1*u.1,List.zipWith (·+·) t.2 u.2)

theorem rd_fourier_sum_term_product (r:ℕ)(t:RDFourierTerm)(Q:List RDFourierTerm)(xs:List ℝ)
    (ht:t.2.length=r)(hQ:∀ u∈Q,u.2.length=r)(hx:xs.length=r):
    rdFourierSum (Q.map (rdFourierTermProduct t)) xs=
      (t.1*rdIncrementFourierTest t.2 xs)*rdFourierSum Q xs:=by
  induction Q with
  | nil=>simp [rdFourierSum]
  | cons u Q ih=>
    have hu:=hQ u List.mem_cons_self
    have hrest:∀ v∈Q,v.2.length=r:=fun v hv=>hQ v (List.mem_cons_of_mem _ hv)
    unfold rdFourierSum at *
    simp only [List.map_cons,List.sum_cons,rdFourierTermProduct,ih hrest]
    rw [←rd_fourier_test_product r t.2 u.2 xs ht hu hx]
    ring

theorem rd_fourier_sum_product (r:ℕ)(P Q:List RDFourierTerm)(xs:List ℝ)
    (hP:∀ t∈P,t.2.length=r)(hQ:∀ u∈Q,u.2.length=r)(hx:xs.length=r):
    rdFourierSum (P.flatMap fun t=>Q.map (rdFourierTermProduct t)) xs=
      rdFourierSum P xs*rdFourierSum Q xs:=by
  induction P with
  | nil=>simp [rdFourierSum]
  | cons t P ih=>
    have ht:=hP t List.mem_cons_self
    have hrest:∀ v∈P,v.2.length=r:=fun v hv=>hP v (List.mem_cons_of_mem _ hv)
    rw [List.flatMap_cons,rd_fourier_sum_append,rd_fourier_sum_term_product r t Q xs ht hQ hx,ih hrest]
    simp only [rdFourierSum,List.map_cons,List.sum_cons]
    ring

theorem rd_fourier_representable_mul (r:ℕ)(F G:List ℝ→ℂ)
    (hF:RDFourierRepresentable r F)(hG:RDFourierRepresentable r G):
    RDFourierRepresentable r (fun xs=>F xs*G xs):=by
  obtain ⟨P,hP,HP⟩:=hF
  obtain ⟨Q,hQ,HQ⟩:=hG
  refine ⟨P.flatMap (fun t=>Q.map (rdFourierTermProduct t)),?_,?_⟩
  · intro v hv
    obtain ⟨t,ht,hv⟩:=List.mem_flatMap.mp hv
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hv
    unfold rdFourierTermProduct
    rw [List.length_zipWith,hP t ht,hQ u hu,min_self]
  · intro xs hx;dsimp only;rw [HP xs hx,HQ xs hx,rd_fourier_sum_product r P Q xs hP hQ hx]

theorem rd_fourier_representable_sub (r:ℕ)(F G:List ℝ→ℂ)
    (hF:RDFourierRepresentable r F)(hG:RDFourierRepresentable r G):
    RDFourierRepresentable r (fun xs=>F xs-G xs):=by
  have H:=rd_fourier_representable_add r F (fun xs=>(-1:ℂ)*G xs) hF
    (rd_fourier_representable_mul r (fun _=>-1) G (rd_fourier_representable_const r (-1)) hG)
  convert H using 1
  funext xs
  ring

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_fourier_test_product
#print axioms RubinsteinDuke.rd_fourier_representable_mul
