import RubinsteinDukeSimpleWalkGridLaw
open Filter
open scoped Topology
namespace RubinsteinDuke

noncomputable def rdWalkComplexGridExpectation (n:ℕ)(d T:ℝ)(r:ℕ)(F:List ℝ→ℂ):ℂ:=
  let m:=rdWalkCount (rdWalkVariance d) (T/(r:ℝ)) n
  rdSignWordExpectation (r*m) (fun as=>F (rdWalkGridIncrementList m (rdWalkDen n) as r))

theorem rd_sign_word_norm_diff (k:ℕ)(F G:List Bool→ℂ):
    ‖rdSignWordExpectation k F-rdSignWordExpectation k G‖≤
      rdSignWordExpectation k (fun as=>‖F as-G as‖):=by
  induction k generalizing F G with
  | zero=>rfl
  | succ k ih=>
    simp only [rdSignWordExpectation]
    rw [←sub_div,show rdSignWordExpectation k (fun as=>F (false::as))+rdSignWordExpectation k (fun as=>F (true::as))-
      (rdSignWordExpectation k (fun as=>G (false::as))+rdSignWordExpectation k (fun as=>G (true::as)))=
      (rdSignWordExpectation k (fun as=>F (false::as))-rdSignWordExpectation k (fun as=>G (false::as)))+
      (rdSignWordExpectation k (fun as=>F (true::as))-rdSignWordExpectation k (fun as=>G (true::as))) by ring,
        norm_div,show ‖(2:ℂ)‖=2 by norm_num]
    exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (ih _ _) (ih _ _))) (by norm_num)

theorem rd_walk_grid_fourier_sum_limit (d T:ℝ)(hd:0≤d)(hT:0≤T)(r:ℕ)(hr:0<r)
    (P:List RDFourierTerm)(hP:∀ t∈P,t.2.length=r):
    Tendsto (fun n=>rdWalkComplexGridExpectation n d T r (rdFourierSum P)) atTop
      (𝓝 (rdGaussianFourierPolynomialValue d T r P)):=by
  induction P with
  | nil=>
    simp [rdWalkComplexGridExpectation,rdFourierSum,rd_sign_word_constant,rdGaussianFourierPolynomialValue]
  | cons t P ih=>
    have ht:=hP t List.mem_cons_self
    have hP':∀ s∈P,s.2.length=r:=fun s hs=>hP s (List.mem_cons_of_mem _ hs)
    have H:=rd_walk_grid_fourier_gaussian_limit d T hd hT r hr t.2 ht
    change Tendsto (fun n=>rdWalkComplexGridExpectation n d T r (rdIncrementFourierTest t.2)) atTop _ at H
    have H1:∀ n:ℕ,rdWalkComplexGridExpectation n d T r (rdFourierSum (t::P))=
      t.1*rdWalkComplexGridExpectation n d T r (rdIncrementFourierTest t.2)+
      rdWalkComplexGridExpectation n d T r (rdFourierSum P):=by
      intro n
      unfold rdWalkComplexGridExpectation
      simp only [rdFourierSum,List.map_cons,List.sum_cons,rd_sign_word_add,rd_sign_word_smul]
    simp only [H1,rdGaussianFourierPolynomialValue,List.map_cons,List.sum_cons] at *
    exact (tendsto_const_nhds.mul H).add (ih hP')

noncomputable def rdGridFourthSum (xs:List ℝ):ℝ:=(xs.map (fun x=>x^4)).sum

theorem rd_grid_fourth_sum_nonnegative (xs:List ℝ):0≤rdGridFourthSum xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [rdGridFourthSum,List.map_cons,List.sum_cons];exact add_nonneg (by positivity) ih

theorem rd_grid_member_fourth_le_sum (xs:List ℝ)(x:ℝ)(hx:x∈xs):x^4≤rdGridFourthSum xs:=by
  induction xs with
  | nil=>simp at hx
  | cons y ys ih=>
    rcases List.mem_cons.mp hx with h|h
    · subst y;exact le_add_of_nonneg_right (rd_grid_fourth_sum_nonnegative ys)
    · exact (ih h).trans (le_add_of_nonneg_left (by positivity))

theorem rd_walk_grid_fourth_sum_exact (m r:ℕ)(D:ℝ):
    rdSignWordExpectation (r*m) (fun as=>rdGridFourthSum (rdWalkGridIncrementList m D as r))=
      (r:ℝ)*((3*(m:ℝ)^2-2*(m:ℝ))/D^4):=by
  induction r with
  | zero=>simp [rdSignWordExpectation,rdGridFourthSum,rdWalkGridIncrementList]
  | succ r ih=>
    rw [Nat.succ_mul,add_comm (r*m) m,rd_sign_word_append_real]
    have H:∀ xs:List Bool,xs.length=m→
      rdSignWordExpectation (r*m) (fun ys=>rdGridFourthSum (rdWalkGridIncrementList m D (xs++ys) (r+1)))=
      ((rdSignWordTotal xs:ℝ)/D)^4+(r:ℝ)*((3*(m:ℝ)^2-2*(m:ℝ))/D^4):=by
      intro xs hx
      have HH:∀ ys:List Bool,rdGridFourthSum (rdWalkGridIncrementList m D (xs++ys) (r+1))=
          ((rdSignWordTotal xs:ℝ)/D)^4+rdGridFourthSum (rdWalkGridIncrementList m D ys r):=by
        intro ys
        simp only [rdWalkGridIncrementList,rdGridFourthSum,List.map_cons,List.sum_cons]
        rw [List.take_append_of_le_length (by omega),List.take_of_length_le (by omega),
          List.drop_append_of_le_length (by omega),List.drop_of_length_le (by omega),List.nil_append]
      rw [rd_sign_word_congr_support (r*m) _ _ (fun ys _=>HH ys),rd_sign_word_add,rd_sign_word_constant,ih]
    rw [rd_sign_word_congr_support m _ _ H,rd_sign_word_add,rd_sign_word_constant]
    simp only [div_pow]
    rw [show (fun as:List Bool=>(rdSignWordTotal as:ℝ)^4/D^4)=
      (fun as=>(D^4)⁻¹*(rdSignWordTotal as:ℝ)^4) by funext as;ring,
      rd_sign_word_smul,rd_sign_word_fourth]
    push_cast
    ring

theorem rd_walk_grid_fourth_sum_bound (n:ℕ)(d T:ℝ)(hd:0≤d)(hT:0≤T)(r:ℕ):
    rdSignWordExpectation (r*rdWalkCount (rdWalkVariance d) (T/(r:ℝ)) n)
      (fun as=>rdGridFourthSum (rdWalkGridIncrementList (rdWalkCount (rdWalkVariance d) (T/(r:ℝ)) n) (rdWalkDen n) as r))≤
        3*(r:ℝ)*(rdWalkVariance d*(T/(r:ℝ)))^2:=by
  rw [rd_walk_grid_fourth_sum_exact]
  let m:=rdWalkCount (rdWalkVariance d) (T/(r:ℝ)) n
  let D:=rdWalkDen n
  let a:=rdWalkVariance d*(T/(r:ℝ))
  have hD:0<D:=by unfold D rdWalkDen;positivity
  have ha:0≤a:=mul_nonneg (rd_walk_variance_nonnegative d hd) (div_nonneg hT (Nat.cast_nonneg _))
  have hm:(m:ℝ)≤a*D^2:=Nat.floor_le (mul_nonneg ha (sq_nonneg _))
  have hq:(m:ℝ)/D^2≤a:=(div_le_iff₀ (sq_pos_of_pos hD)).mpr hm
  have hq0:0≤(m:ℝ)/D^2:=by positivity
  have H:(m:ℝ)^2/D^4≤a^2:=by
    rw [show (m:ℝ)^2/D^4=((m:ℝ)/D^2)^2 by ring]
    exact pow_le_pow_left₀ hq0 hq 2
  change (r:ℝ)*((3*(m:ℝ)^2-2*(m:ℝ))/D^4)≤3*(r:ℝ)*a^2
  have H1:(3*(m:ℝ)^2-2*(m:ℝ))/D^4≤3*a^2:=by
    rw [sub_div,mul_div_assoc]
    linarith [div_nonneg (show 0≤2*(m:ℝ) by positivity) (pow_nonneg hD.le 4)]
  exact (mul_le_mul_of_nonneg_left H1 (Nat.cast_nonneg r)).trans_eq (by ring)

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_walk_grid_fourier_sum_limit
#print axioms RubinsteinDuke.rd_walk_grid_fourth_sum_bound
