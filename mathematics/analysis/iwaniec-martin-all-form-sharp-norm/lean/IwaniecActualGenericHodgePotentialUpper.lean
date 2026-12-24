import IwaniecActualGenericDecayNorm
/-! Generic actual mixed-Hessian reconstruction and full polynomial
far-field upper for a literal CAR exterior pair. The complex realification
instantiation uses its genuine complex adjoints. -/
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {n : ℕ}
local notation "d" => Fin (n+1)
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
local notation "N" => ((n+1:ℕ):ℝ)
def actualCARFirstOrderPotential (P : ActualEuclideanC2Potential d U) (B : d→U→L[ℝ]U) :
    ActualEuclideanC1Test d U where
  value := actualEuclideanExteriorContinuous B P.toActualEuclideanC1Test
  jet i := ⟨fun x=>∑ j,B j (P.hessian i j x),
    continuous_finset_sum _ (fun j _=>(B j).continuous.comp (P.hessian i j).continuous)⟩
  derivative x i := by
    change HasDerivAt (fun t : ℝ=>∑ j,B j (P.jet j (x+t • (Pi.single (M:=fun _ : d=>ℝ) i 1 : d→ℝ)))) (∑ j,B j (P.hessian i j x)) 0
    exact HasDerivAt.fun_sum (fun j _=>(B j).hasFDerivAt.comp_hasDerivAt 0 (P.secondDerivative i j x))

def actualCARExactPrimitive (B : d→U→L[ℝ]U) (P : ActualEuclideanC2Potential d U) : ActualEuclideanC1Test d U :=
  actualCARFirstOrderPotential P (fun j=>-(B j).adjoint)

def actualCARCoexactPrimitive (B : d→U→L[ℝ]U) (P : ActualEuclideanC2Potential d U) : ActualEuclideanC1Test d U :=
  actualCARFirstOrderPotential P (fun j=>-B j)

def actualCARNegativeLaplacian (P : ActualEuclideanC2Potential d U) (x : d→ℝ) : U :=
  -∑ i,P.hessian i i x

theorem actual_CAR_laplacian_decomposition
    (B : d→U→L[ℝ]U)
    (hCAR : ∀ i j v,(B i).adjoint (B j v)+B j ((B i).adjoint v)=if i=j then v else 0)
    (P : ActualEuclideanC2Potential d U) (x : d→ℝ) :
    actualEuclideanExteriorContinuous B (actualCARExactPrimitive B P) x+
      actualEuclideanExteriorContinuous (fun j=>(B j).adjoint) (actualCARCoexactPrimitive B P) x=
      actualCARNegativeLaplacian P x := by
  let A : d→U→L[ℝ]U := fun j=>(B j).adjoint
  change (∑ i,B i (∑ j,(-A j) (P.hessian i j x)))+
    (∑ i,A i (∑ j,(-B j) (P.hessian i j x)))= -∑ i,P.hessian i i x
  simp only [ContinuousLinearMap.neg_apply,Finset.sum_neg_distrib,map_neg,map_sum]
  have hSwap : (∑ i,∑ j,A i (B j (P.hessian i j x)))=∑ i,∑ j,A j (B i (P.hessian i j x)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [P.mixedSymm j i x]
  rw [hSwap,←neg_add,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib]
  have h (j : d) : B i (A j (P.hessian i j x))+A j (B i (P.hessian i j x))=
      if j=i then P.hessian i j x else 0 := by
    calc
      _ = A j (B i (P.hessian i j x))+B i (A j (P.hessian i j x)) := add_comm _ _
      _ = _ := hCAR j i _
  simp_rw [h]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [hne]
  · simp

def actualCARNegEuclideanPrimitive (G : ActualEuclideanC1Test d U) : ActualEuclideanC1Test d U where
  value := -G.value
  jet j := -G.jet j
  derivative x j := (G.derivative x j).neg

theorem actual_CAR_euclidean_neg_exterior (B : d→U→L[ℝ]U) (G : ActualEuclideanC1Test d U) (x : d→ℝ) :
    actualEuclideanExteriorContinuous B (actualCARNegEuclideanPrimitive G) x= -actualEuclideanExteriorContinuous B G x := by
  change (∑ j,B j (-G.jet j x))= -(∑ j,B j (G.jet j x))
  simp only [map_neg,Finset.sum_neg_distrib]

theorem literal_euclidean_CAR_hodge_potential_sharp_upper
    [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    (B : d→U→L[ℝ]U)
    (hCAR : ∀ i j v,(B i).adjoint (B j v)+B j ((B i).adjoint v)=if i=j then v else 0)
    (hExterior : ∀ i j v,B i (B j v)+B j (B i v)=0)
    (P : ActualEuclideanC2Potential d U)
    (R C E D H p : ℝ) (hR : 1≤R) (hC : 0≤C) (hE : 0≤E) (hD : 0≤D) (hH : 0≤H) (hp : 2<p)
    (hF : ∀ x,R≤‖x‖→‖(actualCARExactPrimitive B P).value x‖≤C*‖x‖^(1-N))
    (hG : ∀ x,R≤‖x‖→‖(actualCARCoexactPrimitive B P).value x‖≤E*‖x‖^(1-N))
    (hX : ∀ x,R≤‖x‖→‖actualEuclideanExteriorContinuous B (actualCARExactPrimitive B P) x‖≤D*‖x‖^(-N))
    (hY : ∀ x,R≤‖x‖→‖actualEuclideanExteriorContinuous (fun j=>(B j).adjoint) (actualCARCoexactPrimitive B P) x‖≤H*‖x‖^(-N)) :
    let X := actualEuclideanExteriorContinuous B (actualCARExactPrimitive B P)
    let Y := actualEuclideanExteriorContinuous (fun j=>(B j).adjoint) (actualCARCoexactPrimitive B P)
    (∫ x,‖X x-Y x‖^p)^(1/p)≤(p-1)*(∫ x,‖actualCARNegativeLaplacian P x‖^p)^(1/p) := by
  let F := actualCARExactPrimitive B P
  let G := actualCARCoexactPrimitive B P
  let X := actualEuclideanExteriorContinuous B F
  let Y := actualEuclideanExteriorContinuous (fun j=>(B j).adjoint) G
  have hN : 1≤N := by exact_mod_cast Nat.le_add_left 1 n
  have ha : 0≤N-1 := by linarith
  have hn : 0≤N := by linarith
  obtain ⟨c,hc,hFc⟩ := actual_continuous_tail_decay_global F.value R C (N-1) hR hC ha (by simpa only [neg_sub] using hF)
  obtain ⟨e,he,hGc⟩ := actual_continuous_tail_decay_global G.value R E (N-1) hR hE ha (by simpa only [neg_sub] using hG)
  obtain ⟨d',hd',hXc⟩ := actual_continuous_tail_decay_global X R D N hR hD hn hX
  obtain ⟨h',hh',hYc⟩ := actual_continuous_tail_decay_global Y R H N hR hH hn hY
  have hGneg : ∀ x,‖(actualCARNegEuclideanPrimitive G).value x‖≤e*(1+‖x‖)^(1-N) := by
    intro x
    change ‖-G.value x‖≤_
    rw [norm_neg,←neg_sub]
    exact hGc x
  have hYneg : ∀ x,‖actualEuclideanExteriorContinuous (fun j=>(B j).adjoint) (actualCARNegEuclideanPrimitive G) x‖≤
      h'*(1+‖x‖)^(-N) := by
    intro x
    rw [actual_CAR_euclidean_neg_exterior,norm_neg]
    exact hYc x
  have h := literal_euclidean_decaying_CAR_primitive_norm B hCAR hExterior F (actualCARNegEuclideanPrimitive G) c d' e h'
    hc hd' he hh' (by simpa only [neg_sub] using hFc) hGneg hXc hYneg p hp
  dsimp only at h
  simp only [actual_CAR_euclidean_neg_exterior,sub_neg_eq_add,←sub_eq_add_neg] at h
  change (∫ x,‖X x-Y x‖^p)^(1/p)≤(p-1)*(∫ x,‖X x+Y x‖^p)^(1/p) at h
  have heq (x : d→ℝ) : X x+Y x=actualCARNegativeLaplacian P x := actual_CAR_laplacian_decomposition B hCAR P x
  simp_rw [heq] at h
  exact h

#print axioms IwaniecMartin.actual_CAR_laplacian_decomposition
#print axioms IwaniecMartin.literal_euclidean_CAR_hodge_potential_sharp_upper
end IwaniecMartin
