import IwaniecActualEuclideanDecayNorm

/-! The actual Euclidean decomposition from a twice differentiable
potential, with literal mixed coordinate Hessian. The two first-order
exterior/coexterior primitives are constructed, and the genuine CAR
on coefficients gives dδ+δd=−Δ. -/
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "U" => ActualExteriorSpace d
local notation "N" => ((n+1:ℕ):ℝ)

structure ActualEuclideanC2Potential (ι V : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] extends ActualEuclideanC1Test ι V where
  hessian : ι→ι→C(ι→ℝ,V)
  secondDerivative : ∀ i j x,HasDerivAt (fun s : ℝ=>jet j
    (x+s • (Pi.single (M:=fun _ : ι=>ℝ) i 1 : ι→ℝ))) (hessian i j x) 0
  mixedSymm : ∀ i j x,hessian i j x=hessian j i x

def actualFirstOrderPotential (P : ActualEuclideanC2Potential d U) (B : d→U→L[ℝ]U) :
    ActualEuclideanC1Test d U where
  value := actualEuclideanExteriorContinuous B P.toActualEuclideanC1Test
  jet i := ⟨fun x=>∑ j,B j (P.hessian i j x),
    continuous_finset_sum _ (fun j _=>(B j).continuous.comp (P.hessian i j).continuous)⟩
  derivative x i := by
    change HasDerivAt (fun t : ℝ=>∑ j,B j (P.jet j (x+t • (Pi.single (M:=fun _ : d=>ℝ) i 1 : d→ℝ)))) (∑ j,B j (P.hessian i j x)) 0
    exact HasDerivAt.fun_sum (fun j _=>(B j).hasFDerivAt.comp_hasDerivAt 0 (P.secondDerivative i j x))

def actualExactPrimitive (P : ActualEuclideanC2Potential d U) : ActualEuclideanC1Test d U :=
  actualFirstOrderPotential P (fun j=>-(actualExteriorWedge j).adjoint)

def actualCoexactPrimitive (P : ActualEuclideanC2Potential d U) : ActualEuclideanC1Test d U :=
  actualFirstOrderPotential P (fun j=>-actualExteriorWedge j)

def actualNegativeLaplacian (P : ActualEuclideanC2Potential d U) (x : d→ℝ) : U :=
  -∑ i,P.hessian i i x

theorem actual_two_exterior_laplacian_decomposition (P : ActualEuclideanC2Potential d U) (x : d→ℝ) :
    actualEuclideanExteriorContinuous actualExteriorWedge (actualExactPrimitive P) x+
      actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) (actualCoexactPrimitive P) x=
      actualNegativeLaplacian P x := by
  let B : d→U→L[ℝ]U := actualExteriorWedge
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
      _ = _ := actual_exterior_CAR j i _
  simp_rw [h]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [hne]
  · simp

theorem literal_euclidean_laplacian_potential_upper (P : ActualEuclideanC2Potential d U)
    (R C E D H p : ℝ) (hR : 1≤R) (hC : 0≤C) (hE : 0≤E) (hD : 0≤D) (hH : 0≤H) (hp : 2<p)
    (hF : ∀ x,R≤‖x‖→‖(actualExactPrimitive P).value x‖≤C*‖x‖^(1-N))
    (hG : ∀ x,R≤‖x‖→‖(actualCoexactPrimitive P).value x‖≤E*‖x‖^(1-N))
    (hX : ∀ x,R≤‖x‖→‖actualEuclideanExteriorContinuous actualExteriorWedge (actualExactPrimitive P) x‖≤D*‖x‖^(-N))
    (hY : ∀ x,R≤‖x‖→‖actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) (actualCoexactPrimitive P) x‖≤H*‖x‖^(-N)) :
    let X := actualEuclideanExteriorContinuous actualExteriorWedge (actualExactPrimitive P)
    let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) (actualCoexactPrimitive P)
    (∫ x,‖X x+Y x‖^p)^(1/p)≤(p-1)*(∫ x,‖X x-Y x‖^p)^(1/p) := by
  let F := actualExactPrimitive P
  let G := actualCoexactPrimitive P
  have hN : 1≤N := by exact_mod_cast Nat.le_add_left 1 n
  have ha : 0≤N-1 := by linarith
  have hn : 0≤N := by linarith
  obtain ⟨c,hc,hFc⟩ := actual_continuous_tail_decay_global F.value R C (N-1) hR hC ha (by
    simpa only [neg_sub] using hF)
  obtain ⟨e,he,hGc⟩ := actual_continuous_tail_decay_global G.value R E (N-1) hR hE ha (by
    simpa only [neg_sub] using hG)
  obtain ⟨d',hd',hXc⟩ := actual_continuous_tail_decay_global (actualEuclideanExteriorContinuous actualExteriorWedge F)
    R D N hR hD hn hX
  obtain ⟨h',hh',hYc⟩ := actual_continuous_tail_decay_global (actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G)
    R H N hR hH hn hY
  exact literal_euclidean_decaying_primitive_norm F G c d' e h' hc hd' he hh'
    (by simpa only [neg_sub] using hFc) (by simpa only [neg_sub] using hGc) hXc hYc p hp

#print axioms IwaniecMartin.actualFirstOrderPotential
#print axioms IwaniecMartin.actual_two_exterior_laplacian_decomposition
#print axioms IwaniecMartin.literal_euclidean_laplacian_potential_upper
end IwaniecMartin
