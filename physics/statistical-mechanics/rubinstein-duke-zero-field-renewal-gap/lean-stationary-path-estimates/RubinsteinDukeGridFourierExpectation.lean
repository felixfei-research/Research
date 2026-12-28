import RubinsteinDukeGridSpanLipschitz
open Finset Filter
open scoped Topology
namespace RubinsteinDuke

noncomputable def rdComplexGridExpectation (n:ℕ)(d T:ℝ)(r:ℕ)(F:List ℝ→ℂ):ℂ:=
  rdComplexStationaryWordExpectation n d (r*rdCubicClockAttemptCount n d (T/(r:ℝ)))
    (fun S as=>F (rdNativeGridIncrementList d (rdCubicClockAttemptCount n d (T/(r:ℝ))) S as r))

theorem rd_complex_word_expectation_add (n:ℕ)(d:ℝ)(k:ℕ)(F G:List (RDAttempt n)→ℂ):
    rdComplexWordExpectation n d k (fun as=>F as+G as)=
    rdComplexWordExpectation n d k F+rdComplexWordExpectation n d k G:=by
  induction k generalizing F G with
  | zero=>rfl
  | succ k ih=>simp only [rdComplexWordExpectation,ih,mul_add,Finset.sum_add_distrib]

theorem rd_complex_stationary_word_add (n:ℕ)(d:ℝ)(k:ℕ)(F G:Finset (Fin (n+1))→List (RDAttempt n)→ℂ):
    rdComplexStationaryWordExpectation n d k (fun S as=>F S as+G S as)=
    rdComplexStationaryWordExpectation n d k F+rdComplexStationaryWordExpectation n d k G:=by
  unfold rdComplexStationaryWordExpectation
  simp only [rd_complex_word_expectation_add,mul_add,Finset.sum_add_distrib]

theorem rd_complex_grid_fourier_sum_limit (d T:ℝ)(hd:0≤d)(hT:0≤T)(r:ℕ)(hr:0<r)
    (P:List RDFourierTerm)(hP:∀ t∈P,t.2.length=r):
    Tendsto (fun n=>rdComplexGridExpectation n d T r (rdFourierSum P)) atTop
      (𝓝 ((P.map (fun t=>t.1*rdGaussianJointIncrementFactor d (t.2.map (fun θ=>(θ,T/(r:ℝ)))))).sum)):=by
  induction P with
  | nil=>
    have H:∀ n:ℕ,rdComplexGridExpectation n d T r (rdFourierSum [])=0:=by
      intro n
      unfold rdComplexGridExpectation
      simpa [rdFourierSum] using rd_complex_stationary_word_constant n d hd
        (r*rdCubicClockAttemptCount n d (T/(r:ℝ))) 0
    simp only [H,List.map_nil,List.sum_nil]
    exact tendsto_const_nhds
  | cons t P ih=>
    have ht:=hP t List.mem_cons_self
    have hP':∀ s∈P,s.2.length=r:=fun s hs=>hP s (List.mem_cons_of_mem _ hs)
    have H:=rd_actual_grid_fourier_test_gaussian_limit d T hd hT t.2 (by omega)
    rw [ht] at H
    change Tendsto (fun n=>rdComplexGridExpectation n d T r (rdIncrementFourierTest t.2)) atTop _ at H
    have H1:∀ n:ℕ,rdComplexGridExpectation n d T r (rdFourierSum (t::P))=
        t.1*rdComplexGridExpectation n d T r (rdIncrementFourierTest t.2)+
        rdComplexGridExpectation n d T r (rdFourierSum P):=by
      intro n
      unfold rdComplexGridExpectation
      simp only [rdFourierSum,List.map_cons,List.sum_cons,rd_complex_stationary_word_add,rd_complex_stationary_word_smul]
    simp only [H1,List.map_cons,List.sum_cons]
    exact (tendsto_const_nhds.mul H).add (ih hP')

theorem rd_complex_grid_representable_limit (d T:ℝ)(hd:0≤d)(hT:0≤T)(r:ℕ)(hr:0<r)
    (F:List ℝ→ℂ)(hF:RDFourierRepresentable r F):
    ∃ z:ℂ,Tendsto (fun n=>rdComplexGridExpectation n d T r F) atTop (𝓝 z):=by
  obtain ⟨P,hP,hEq⟩:=hF
  refine ⟨_,(rd_complex_grid_fourier_sum_limit d T hd hT r hr P hP).congr ?_⟩
  intro n
  unfold rdComplexGridExpectation
  congr 1
  funext S as
  exact (hEq _ (rd_native_grid_increment_length _ _ _ _ _)).symm

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_complex_grid_fourier_sum_limit
#print axioms RubinsteinDuke.rd_complex_grid_representable_limit
