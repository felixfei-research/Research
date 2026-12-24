import CriticalRange.ActualStationaryAnchoredCompactPath
import CriticalRange.ActualDensePathFourierAnnihilation
import CriticalRange.ActualFBMFiniteFourierMixing

/-! The verified actual finite Fourier mixing acts on the exact
cylinders of the stationary compact anchored path law. The finite
continuous linear test is resolved into coordinate weights, not
treated as a replacement Gaussian observation. -/

open Bornology Filter Set Function MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal BigOperators Topology

namespace CriticalRange
noncomputable section

private theorem finite_spatial_clm_coordinate_weights {I : Type*} [Fintype I] (d : ℕ)
    (L : (I → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) :
    ∃ a : Fin d → I → ℝ, ∀ z : I → EuclideanSpace ℝ (Fin d),
      L z = ∑ i, ∑ j, a i j * z j i := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let U : E ≃L[ℝ] (Fin d → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let Lj (j : I) : E →L[ℝ] ℝ := L.comp (ContinuousLinearMap.single ℝ (fun _ : I => E) j)
  let Mj (j : I) : (Fin d → ℝ) →L[ℝ] ℝ := (Lj j).comp U.symm.toContinuousLinearMap
  let S (i : Fin d) : ℝ →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) i
  let a (i : Fin d) (j : I) : ℝ := Mj j (S i 1)
  have hLine (j : I) (i : Fin d) (u : ℝ) : Mj j (S i u) = a i j*u := by
    let g := (Mj j).comp (S i)
    change g u = g 1*u
    calc
      _ = g (u • (1:ℝ)) := by rw [smul_eq_mul,mul_one]
      _ = u*g 1 := by rw [map_smul,smul_eq_mul]
      _ = _ := mul_comm _ _
  have hLj (j : I) (v : E) : Lj j v = ∑ i, a i j * v i := by
    have hv (i : Fin d) : U v i = v i := rfl
    calc
      Lj j v = Mj j (U v) := by
        change Lj j v = Lj j (U.symm (U v))
        rw [U.symm_apply_apply]
      _ = ∑ i, Mj j (S i (U v i)) :=
        (ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin d => ℝ) (Mj j) (U v)).symm
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [hLine,hv]
  refine ⟨a,?_⟩
  intro z
  calc
    L z = ∑ j, Lj j (z j) :=
      (ContinuousLinearMap.sum_comp_single ℝ (fun _ : I => E) L z).symm
    _ = ∑ j, ∑ i, a i j * z j i :=
      Finset.sum_congr rfl fun j _ => hLj j (z j)
    _ = _ := Finset.sum_comm

variable {Ω T V : Type} [MeasurableSpace Ω] [MetricSpace T]
variable [MeasurableSpace V] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [BorelSpace V]
variable [CompactSpace T] [SecondCountableTopology T] {d : ℕ}
variable [MeasurableSpace C(T,EuclideanSpace ℝ (Fin d))]
variable [BorelSpace C(T,EuclideanSpace ℝ (Fin d))]

/-- Character decorrelation for actual compact anchored path
representatives, for every true finite cylinder on each path. -/
theorem literal_fbm_anchored_compact_path_fourier_mixing
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun v => x (ω,v)))
    (H : ℝ) (hH : H<1) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (t : T → V) (ht : Continuous t) (b : V) (D : Set T) (I J : Finset D)
    (L : (I → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)
    (R : (J → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) :
    Tendsto (fun k : V => ∫ ω,
      densePathFourierCharacter D I L (literalFBMAnchoredCompactPath x t b ω) *
      densePathFourierCharacter D J R (literalFBMAnchoredCompactPath x t (b+k) ω) ∂P)
      (cobounded V) (𝓝
        ((∫ ω, densePathFourierCharacter D I L (literalFBMAnchoredCompactPath x t b ω) ∂P) *
         (∫ ω, densePathFourierCharacter D J R (literalFBMAnchoredCompactPath x t b ω) ∂P))) := by
  let sI : I → V := fun j => t ((j:D):T)
  let sJ : J → V := fun j => t ((j:D):T)
  obtain ⟨a,ha⟩ := finite_spatial_clm_coordinate_weights d L
  obtain ⟨q,hq⟩ := finite_spatial_clm_coordinate_weights d R
  have hrepr {K : Finset D} (F : (K → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)
      (w : Fin d → K → ℝ) (hF : ∀ z : K → EuclideanSpace ℝ (Fin d),
        F z = ∑ i, ∑ j, w i j * z j i) (c : V) :
      (fun ω => densePathFourierCharacter D K F (literalFBMAnchoredCompactPath x t c ω)) =ᵐ[P]
        literalFBMAnchoredGridFourier x c (fun j : K => t ((j:D):T)) w := by
    filter_upwards [literal_fbm_anchored_compact_path_ae_eval P x hcx t ht c] with ω hω
    have heq : finiteDensePathEval D K (literalFBMAnchoredCompactPath x t c ω) =
        (fun j : K => x (ω,c+t ((j:D):T))-x (ω,c)) := by
      funext j
      exact hω ((j:D):T)
    unfold densePathFourierCharacter
    rw [heq,hF] <;> rfl
  have hL (c : V) := hrepr L a ha c
  have hR (c : V) := hrepr R q hq c
  have hCorr (k : V) : (∫ ω,
        densePathFourierCharacter D I L (literalFBMAnchoredCompactPath x t b ω) *
        densePathFourierCharacter D J R (literalFBMAnchoredCompactPath x t (b+k) ω) ∂P) =
      ∫ ω, literalFBMAnchoredGridFourier x b sI a ω *
        literalFBMAnchoredGridFourier x (b+k) sJ q ω ∂P :=
    integral_congr_ae ((hL b).mul (hR (b+k)))
  rw [integral_congr_ae (hL b),integral_congr_ae (hR b)]
  simp_rw [hCorr]
  exact literal_fbm_anchored_finite_fourier_mixing P x hx H hH law b sI sJ a q

end
end CriticalRange
