import IwaniecActualLaplacianPotential

/-! The second sign of the physical coexact primitive reverses the
norm ratio. For the actual Laplacian potential, the Hodge difference
therefore obeys the p−1 norm bound relative to the input −ΔP, under
the original far-field decay assumptions. -/
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "U" => ActualExteriorSpace d
local notation "N" => ((n+1:ℕ):ℝ)

def actualNegEuclideanPrimitive (G : ActualEuclideanC1Test d U) : ActualEuclideanC1Test d U where
  value := -G.value
  jet j := -G.jet j
  derivative x j := (G.derivative x j).neg

theorem actual_euclidean_neg_exterior (B : d→U→L[ℝ]U) (G : ActualEuclideanC1Test d U) (x : d→ℝ) :
    actualEuclideanExteriorContinuous B (actualNegEuclideanPrimitive G) x= -actualEuclideanExteriorContinuous B G x := by
  change (∑ j,B j (-G.jet j x))= -(∑ j,B j (G.jet j x))
  simp only [map_neg,Finset.sum_neg_distrib]

theorem literal_euclidean_hodge_potential_sharp_upper (P : ActualEuclideanC2Potential d U)
    (R C E D H p : ℝ) (hR : 1≤R) (hC : 0≤C) (hE : 0≤E) (hD : 0≤D) (hH : 0≤H) (hp : 2<p)
    (hF : ∀ x,R≤‖x‖→‖(actualExactPrimitive P).value x‖≤C*‖x‖^(1-N))
    (hG : ∀ x,R≤‖x‖→‖(actualCoexactPrimitive P).value x‖≤E*‖x‖^(1-N))
    (hX : ∀ x,R≤‖x‖→‖actualEuclideanExteriorContinuous actualExteriorWedge (actualExactPrimitive P) x‖≤D*‖x‖^(-N))
    (hY : ∀ x,R≤‖x‖→‖actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) (actualCoexactPrimitive P) x‖≤H*‖x‖^(-N)) :
    let X := actualEuclideanExteriorContinuous actualExteriorWedge (actualExactPrimitive P)
    let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) (actualCoexactPrimitive P)
    (∫ x,‖X x-Y x‖^p)^(1/p)≤(p-1)*(∫ x,‖actualNegativeLaplacian P x‖^p)^(1/p) := by
  let F := actualExactPrimitive P
  let G := actualCoexactPrimitive P
  let X := actualEuclideanExteriorContinuous actualExteriorWedge F
  let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G
  have hN : 1≤N := by exact_mod_cast Nat.le_add_left 1 n
  have ha : 0≤N-1 := by linarith
  have hn : 0≤N := by linarith
  obtain ⟨c,hc,hFc⟩ := actual_continuous_tail_decay_global F.value R C (N-1) hR hC ha (by simpa only [neg_sub] using hF)
  obtain ⟨e,he,hGc⟩ := actual_continuous_tail_decay_global G.value R E (N-1) hR hE ha (by simpa only [neg_sub] using hG)
  obtain ⟨d',hd',hXc⟩ := actual_continuous_tail_decay_global X R D N hR hD hn hX
  obtain ⟨h',hh',hYc⟩ := actual_continuous_tail_decay_global Y R H N hR hH hn hY
  have hGneg : ∀ x,‖(actualNegEuclideanPrimitive G).value x‖≤e*(1+‖x‖)^(1-N) := by
    intro x
    change ‖-G.value x‖≤_
    rw [norm_neg,←neg_sub]
    exact hGc x
  have hYneg : ∀ x,‖actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) (actualNegEuclideanPrimitive G) x‖≤
      h'*(1+‖x‖)^(-N) := by
    intro x
    rw [actual_euclidean_neg_exterior,norm_neg]
    exact hYc x
  have h := literal_euclidean_decaying_primitive_norm F (actualNegEuclideanPrimitive G) c d' e h'
    hc hd' he hh' (by simpa only [neg_sub] using hFc) hGneg hXc hYneg p hp
  dsimp only at h
  simp only [actual_euclidean_neg_exterior,sub_neg_eq_add,←sub_eq_add_neg] at h
  change (∫ x,‖X x-Y x‖^p)^(1/p)≤(p-1)*(∫ x,‖X x+Y x‖^p)^(1/p) at h
  have heq (x : d→ℝ) : X x+Y x=actualNegativeLaplacian P x := actual_two_exterior_laplacian_decomposition P x
  simp_rw [heq] at h
  exact h

#print axioms IwaniecMartin.actualNegEuclideanPrimitive
#print axioms IwaniecMartin.literal_euclidean_hodge_potential_sharp_upper
end IwaniecMartin
