import IwaniecActualDenseOperatorExtension
/-! The manuscript's complex Hodge-potential upper now gives a theorem
for the actual Mathlib Lp operator on the full direct-sum exterior
algebra. The *analytic realization interface* is explicit: dense
linear multiplier domain, genuine C2 Poisson potentials with their
standard far-field estimates, and Fourier agreement on the actual
compact witness class. None of these assumptions stipulates a norm
constant or the target inequality. The bounded extension and sharp
constant are derived. -/
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin

local instance {n : ℕ} : InnerProductSpace ℝ (ActualComplexExteriorSpace (Fin (n+1))) :=
  InnerProductSpace.rclikeToReal ℂ _

structure ActualComplexHodgePotentialData (n : ℕ) where
  P : ActualEuclideanC2Potential (Fin (n+1)) (ActualComplexExteriorSpace (Fin (n+1)))
  R : ℝ
  C : ℝ
  E : ℝ
  D : ℝ
  H : ℝ
  radius : 1≤R
  nonnegC : 0≤C
  nonnegE : 0≤E
  nonnegD : 0≤D
  nonnegH : 0≤H
  exactDecay : ∀ x,R≤‖x‖→‖(actualCARExactPrimitive actualComplexRealWedge P).value x‖≤C*‖x‖^(1-((n+1:ℕ):ℝ))
  coexactDecay : ∀ x,R≤‖x‖→‖(actualCARCoexactPrimitive actualComplexRealWedge P).value x‖≤E*‖x‖^(1-((n+1:ℕ):ℝ))
  exactDerivativeDecay : ∀ x,R≤‖x‖→‖actualEuclideanExteriorContinuous actualComplexRealWedge
    (actualCARExactPrimitive actualComplexRealWedge P) x‖≤D*‖x‖^(-((n+1:ℕ):ℝ))
  coexactDerivativeDecay : ∀ x,R≤‖x‖→‖actualEuclideanExteriorContinuous (fun j=>(actualComplexRealWedge j).adjoint)
    (actualCARCoexactPrimitive actualComplexRealWedge P) x‖≤H*‖x‖^(-((n+1:ℕ):ℝ))

variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "V" => ActualComplexExteriorSpace d

def ActualComplexHodgePotentialData.input (Q : ActualComplexHodgePotentialData n) : C(d→ℝ,V) :=
  actualEuclideanExteriorContinuous actualComplexRealWedge (actualCARExactPrimitive actualComplexRealWedge Q.P)+
    actualEuclideanExteriorContinuous (fun j=>(actualComplexRealWedge j).adjoint) (actualCARCoexactPrimitive actualComplexRealWedge Q.P)

def ActualComplexHodgePotentialData.output (Q : ActualComplexHodgePotentialData n) : C(d→ℝ,V) :=
  actualEuclideanExteriorContinuous actualComplexRealWedge (actualCARExactPrimitive actualComplexRealWedge Q.P)-
    actualEuclideanExteriorContinuous (fun j=>(actualComplexRealWedge j).adjoint) (actualCARCoexactPrimitive actualComplexRealWedge Q.P)

theorem actual_complex_Hodge_input_laplacian (Q : ActualComplexHodgePotentialData n) (x : d→ℝ) :
    Q.input x=actualCARNegativeLaplacian Q.P x :=
  actual_CAR_laplacian_decomposition actualComplexRealWedge actual_complex_real_CAR Q.P x

theorem actual_complex_potential_Lp_upper (Q : ActualComplexHodgePotentialData n) (p : ℝ) (hp : 2<p)
    (hf : MemLp Q.input (ENNReal.ofReal p)) (hg : MemLp Q.output (ENNReal.ofReal p)) :
    ‖hg.toLp Q.output‖≤(p-1)*‖hf.toLp Q.input‖ := by
  rw [actual_Lp_norm_eq_power_root volume p (by linarith) Q.output hg,
    actual_Lp_norm_eq_power_root volume p (by linarith) Q.input hf]
  have h := literal_complex_euclidean_Hodge_potential_sharp_upper Q.P Q.R Q.C Q.E Q.D Q.H p Q.radius
    Q.nonnegC Q.nonnegE Q.nonnegD Q.nonnegH hp Q.exactDecay Q.coexactDecay Q.exactDerivativeDecay Q.coexactDerivativeDecay
  dsimp only at h
  change (∫ x,‖Q.output x‖^p)^(1/p)≤(p-1)*(∫ x,‖actualCARNegativeLaplacian Q.P x‖^p)^(1/p) at h
  simpa only [←actual_complex_Hodge_input_laplacian Q] using h

variable (m : ℕ) (p : ℝ)
local notation "I" => Fin (m+2)
local notation "W" => ActualComplexExteriorSpace I
local notation "L" => Lp W (ENNReal.ofReal p) (volume : Measure (I→ℝ))
variable [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal p)]

theorem actual_complex_Hodge_Lp_sharp_from_analytic_realization
    (hp : 2<p)
    (D : Submodule ℝ L) (A : D→ₗ[ℝ]L)
    (hDense : DenseRange (D.subtypeL : D→L))
    (hPotential : ∀ x : D,∃ Q : ActualComplexHodgePotentialData (m+1),
      ∃ hf : MemLp Q.input (ENNReal.ofReal p),∃ hg : MemLp Q.output (ENNReal.ofReal p),
      hf.toLp Q.input=(x:L) ∧ hg.toLp Q.output=A x)
    (hFourierAgreement : ∀ f g : C(I→ℝ,W),
      ∀ (hf : MemLp f (ENNReal.ofReal p)) (hg : MemLp g (ENNReal.ofReal p)),
      HasCompactSupport f → HasCompactSupport g → MemLp f 2 → MemLp g 2 →
      (∀ ξ,actualCoordinateFourier g ξ=actualLiteralComplexHodgeSymbol ξ (actualCoordinateFourier f ξ)) →
      ∃ x : D,(x:L)=hf.toLp f ∧ A x=hg.toLp g) :
    ∃ T : L→L[ℝ]L,(∀ x : D,T x=A x) ∧ ‖T‖=p-1 ∧
      ∀ (r : ℕ),r≤m→∀ C<p-1,
        ∃ f g : C(I→ℝ,W),∃ hf : MemLp f (ENNReal.ofReal p),∃ hg : MemLp g (ENNReal.ofReal p),
          (∀ x,ActualComplexExteriorDegree (r+1) (f x)) ∧
          (∀ x,ActualComplexExteriorDegree (r+1) (g x)) ∧
          T (hf.toLp f)=hg.toLp g ∧ 0<‖hf.toLp f‖ ∧ C*‖hf.toLp f‖<‖hg.toLp g‖ := by
  have hBd (x : D) : ‖A x‖≤(p-1)*‖x‖ := by
    obtain ⟨Q,hf,hg,hx,hy⟩ := hPotential x
    change ‖A x‖≤(p-1)*‖(x:L)‖
    rw [←hx,←hy]
    exact actual_complex_potential_Lp_upper Q p hp hf hg
  obtain ⟨T,hT,hU⟩ := actual_dense_linear_operator_bound D A hDense (p-1) (by linarith) hBd
  have hW (r : ℕ) (hr : r≤m) (C : ℝ) (hC : C<p-1) :
      ∃ f g : C(I→ℝ,W),∃ hf : MemLp f (ENNReal.ofReal p),∃ hg : MemLp g (ENNReal.ofReal p),
        (∀ x,ActualComplexExteriorDegree (r+1) (f x)) ∧
        (∀ x,ActualComplexExteriorDegree (r+1) (g x)) ∧
        T (hf.toLp f)=hg.toLp g ∧ 0<‖hf.toLp f‖ ∧ C*‖hf.toLp f‖<‖hg.toLp g‖ := by
    obtain ⟨f,g,hf,hg,hfK,hgK,hf2,hg2,hFd,hGd,hFour,hp',hRatio⟩ :=
      actual_all_degree_Lp_Fourier_lower_witness m r hr p C hp hC
    obtain ⟨x,hx,hy⟩ := hFourierAgreement f g hf hg hfK hgK hf2 hg2 hFour
    refine ⟨f,g,hf,hg,hFd,hGd,?_,hp',hRatio⟩
    rw [←hx,hT,hy]
  have hN : ‖T‖=p-1 := by
    apply actual_operator_norm_from_upper_and_sharp_witnesses T (p-1) hU
    intro C hC
    obtain ⟨f,g,hf,hg,_,_,hEq,hp',hRatio⟩ := hW 0 (Nat.zero_le m) C hC
    exact ⟨hf.toLp f,hp',hEq ▸ hRatio⟩
  exact ⟨T,hT,hN,hW⟩

#print axioms IwaniecMartin.actual_complex_Hodge_input_laplacian
#print axioms IwaniecMartin.actual_complex_potential_Lp_upper
#print axioms IwaniecMartin.actual_complex_Hodge_Lp_sharp_from_analytic_realization
end IwaniecMartin
