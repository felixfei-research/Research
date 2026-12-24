import IwaniecActualRealFourierIntegral

/-! The all-nontrivial-degree sharp lower witnesses are actual Fourier
multiplier witnesses. The fields are genuinely continuous, integrable,
have the original homogeneous degree, and the Fourier transform fixes
their image uniquely on the continuous integrable class. -/
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 140000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped FourierTransform RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "U" => ActualExteriorSpace d
local notation "V" => ActualComplexExteriorSpace d

def ActualComplexExteriorDegree (k : ℕ) (z : V) : Prop :=
  ∀ S : Finset d,S.card≠k→z S=0

theorem actual_real_exterior_embed_degree (k : ℕ) (u : U) (h : ActualExteriorDegree k u) :
    ActualComplexExteriorDegree k (actualRealExteriorEmbed u) := by
  intro S hS
  rw [actual_real_exterior_embed_apply,h S hS]
  simp

theorem actual_real_exterior_embed_integrable (F : (d→ℝ)→U) (hF : Continuous F) (hI : Integrable F) :
    Integrable (fun x=>actualRealExteriorEmbed (F x)) := by
  apply hI.norm.mono' (actual_real_exterior_embed_continuous.comp hF).aestronglyMeasurable
  filter_upwards [] with x
  change ‖actualRealExteriorEmbed (F x)‖ ≤ ‖F x‖
  rw [actual_real_exterior_embed_norm]

theorem actual_compact_integrable_exterior_plus_minus
    (F G : ActualEuclideanC1Test d U)
    (c : ℝ) (hc : 0≤c) (hFj : ∀ j,ActualCubeSupport c (F.jet j)) (hGj : ∀ j,ActualCubeSupport c (G.jet j)) :
    let X := actualEuclideanExteriorContinuous actualExteriorWedge F
    let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G
    Integrable (fun x=>actualRealExteriorEmbed (X x+Y x)) ∧
    Integrable (fun x=>actualRealExteriorEmbed (X x-Y x)) := by
  dsimp only
  let X := actualEuclideanExteriorContinuous actualExteriorWedge F
  let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G
  have hX := actual_euclidean_exterior_support actualExteriorWedge F c hFj
  have hY := actual_euclidean_exterior_support (fun j=>(actualExteriorWedge j).adjoint) G c hGj
  have hI (Z : C(d→ℝ,U)) (hZ : ActualCubeSupport c Z) : Integrable Z := by
    have h := actual_cube_support_weight_integrable Z (fun _=>1) c hc hZ continuous_const
    simpa using h
  exact ⟨actual_real_exterior_embed_integrable _ (X.continuous.add Y.continuous) ((hI X hX).add (hI Y hY)),
    actual_real_exterior_embed_integrable _ (X.continuous.sub Y.continuous) ((hI X hX).sub (hI Y hY))⟩

theorem actual_fourier_multiplier_unique (f g h : C(d→ℝ,V)) (hg : Integrable g) (hh : Integrable h)
    (hG : ∀ ξ,actualCoordinateFourier g ξ=actualComplexHodgeSymbol ξ (actualCoordinateFourier f ξ))
    (hH : ∀ ξ,actualCoordinateFourier h ξ=actualComplexHodgeSymbol ξ (actualCoordinateFourier f ξ)) :
    g=h := by
  apply ContinuousMap.ext
  intro x
  exact congrFun (actual_coordinate_Fourier_injective g h g.continuous h.continuous hg hh
    (fun ξ=>(hG ξ).trans (hH ξ).symm)) x

theorem actual_all_degree_Fourier_multiplier_lower_witness (m r : ℕ) (hr : r≤m) (p C : ℝ)
    (hp : 2<p) (hC : C<p-1) :
    ∃ f g : C(Fin (m+2)→ℝ,ActualComplexExteriorSpace (Fin (m+2))),
      Integrable f ∧ Integrable g ∧
      (∀ x,ActualComplexExteriorDegree (r+1) (f x)) ∧
      (∀ x,ActualComplexExteriorDegree (r+1) (g x)) ∧
      (∀ ξ,actualCoordinateFourier g ξ=actualComplexHodgeSymbol ξ (actualCoordinateFourier f ξ)) ∧
      0<(∫ x,‖f x‖^p)^(1/p) ∧
      C*(∫ x,‖f x‖^p)^(1/p)<(∫ x,‖g x‖^p)^(1/p) := by
  have h := actual_all_degree_exterior_lower_witness m r hr p C hp hC
  rw [Nat.add_comm 2 m] at h
  obtain ⟨F,G,c,hc,hF,hG,hFj,hGj,hFd,hGd,hXd,hYd,hP,hR⟩ := h
  let X := actualEuclideanExteriorContinuous actualExteriorWedge F
  let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G
  let f : C(Fin (m+2)→ℝ,ActualComplexExteriorSpace (Fin (m+2))) :=
    ⟨fun x=>actualRealExteriorEmbed (X x+Y x),actual_real_exterior_embed_continuous.comp (X.continuous.add Y.continuous)⟩
  let g : C(Fin (m+2)→ℝ,ActualComplexExteriorSpace (Fin (m+2))) :=
    ⟨fun x=>actualRealExteriorEmbed (X x-Y x),actual_real_exterior_embed_continuous.comp (X.continuous.sub Y.continuous)⟩
  obtain ⟨hIf,hIg⟩ := actual_compact_integrable_exterior_plus_minus F G c hc hFj hGj
  refine ⟨f,g,hIf,hIg,fun x=>?_,fun x=>?_,fun ξ=>?_,?_,?_⟩
  · apply actual_real_exterior_embed_degree
    intro S hS
    change X x S+Y x S=0
    rw [hXd x S hS,hYd x S hS,add_zero]
  · apply actual_real_exterior_embed_degree
    intro S hS
    change X x S-Y x S=0
    rw [hXd x S hS,hYd x S hS,sub_self]
  · exact (actual_real_compact_Fourier_Hodge_all_frequencies F G c hc hF hG hFj hGj ξ).symm
  · change 0 < (∫ x,‖actualRealExteriorEmbed (X x+Y x)‖^p)^(1/p)
    simp_rw [actual_real_exterior_embed_norm]
    exact hP
  · change C*(∫ x,‖actualRealExteriorEmbed (X x+Y x)‖^p)^(1/p)<
      (∫ x,‖actualRealExteriorEmbed (X x-Y x)‖^p)^(1/p)
    simp_rw [actual_real_exterior_embed_norm]
    exact hR

#print axioms IwaniecMartin.actual_real_exterior_embed_degree
#print axioms IwaniecMartin.actual_fourier_multiplier_unique
#print axioms IwaniecMartin.actual_all_degree_Fourier_multiplier_lower_witness
end IwaniecMartin
