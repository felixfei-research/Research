import TFIMTrotterGaussianMatch
import TFIMActualCovarianceSplit
namespace SignedTFIM
open MeasureTheory Filter Set
open scoped Topology Matrix
variable {N : Type*} [Fintype N] [DecidableEq N]

set_option maxHeartbeats 2500000 in
theorem actualTrotter_mesh_covariance
    (J P : Matrix N N ℝ) (B h : N → ℝ) (η γ c δ Λ E C : ℝ)
    (hη : 0 < η) (hB : ∀ i, η ≤ B i) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hγlt : γ < 2*η)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hP : Pᵀ=P) (hPQ : P*(J+Λ • (1 : Matrix N N ℝ))=1)
    (F : (N → Bool) → ℝ) (hF : ∀ a, |F a| ≤ C) (n m : ℕ)
    (hI : Integrable (fun x : EuclideanSpace ℝ (N × ZMod ((n+1)+(m+1))) =>
      Real.exp (-actualQuadraticPart P x)) volume)
    (hFin : IsFiniteMeasure (gibbsMeasure volume
      (finiteTFIMGaussianPotential (M := (n+1)+(m+1)) P B h δ)))
    (hSolve : ∀ s, s ≠ 0 → ActualScalarGradientAvailable (M := (n+1)+(m+1)) P B h δ γ c s 0) :
    |trotterTraceCovariance (transverseGenerator B) (spatialGenerator J h+E • 1) F δ (n+1) (m+1)| ≤
      ((Fintype.card (N → Bool × Bool) : ℝ)* (C*C) * (Fintype.card N : ℝ)/2 +
        (2*actualSliceDerivativeConstant N C)^2 * (Fintype.card N : ℝ) *
          cycleWeightedRow (2*η) (2*γ) δ/c) *
      Real.exp (-γ*(min (n+1) (m+1):ℕ)*δ) := by
  let M := (n+1)+(m+1)
  let I := N × ZMod M
  let X := EuclideanSpace ℝ I
  let ν := gibbsMeasure volume (finiteTFIMGaussianPotential (M := M) P B h δ)
  let Z := (ν Set.univ).toReal
  let j : ZMod M := (n+1:ℕ)
  let A := fun σ => timeSliceObservable (M := M) 0 F σ
  let D := fun σ => timeSliceObservable (M := M) j F σ
  let f := gaussianObservableMean B h δ A
  let g := gaussianObservableMean B h δ D
  let u := gaussianObservableMean B h δ (fun σ => D σ*A σ)
  letI : IsFiniteMeasure ν := hFin
  have hB' i : 0 < B i := hη.trans_le (hB i)
  have hZ : 0 < Z :=
    (actualTrotter_gaussian_pair_ratio J P B h hB' δ Λ E hδ hP hPQ n m F F hI).1
  have hConn := actualTrotter_gaussian_connected J P B h hB' δ Λ E hδ hP hPQ n m F hI
  change _ = (∫ x, u x ∂ν)/Z - (∫ x, g x ∂ν)/Z * ((∫ x, f x ∂ν)/Z) at hConn
  rw [hConn]
  have hJval : j.val = n+1 := ZMod.val_natCast_of_lt (by unfold M; omega)
  have hNe : (0:ZMod M) ≠ j := by
    intro h
    have H : j.val = 0 := by rw [← h,ZMod.val_zero]
    omega
  have hfC : Continuous f := gaussianObservableMean_continuous _ _ _ _
  have hgC : Continuous g := gaussianObservableMean_continuous _ _ _ _
  have huC : Continuous u := gaussianObservableMean_continuous _ _ _ _
  have hfb x : |f x| ≤ C := gaussianObservableMean_abs_le _ _ _ _ _ (fun _ => hF _) x
  have hgb x : |g x| ≤ C := gaussianObservableMean_abs_le _ _ _ _ _ (fun _ => hF _) x
  have hub x : |u x| ≤ C*C := by
    apply gaussianObservableMean_abs_le
    intro σ
    rw [abs_mul]
    exact mul_le_mul (hF _) (hF _) (abs_nonneg _) hC
  have ui := (integrable_const (C*C) (μ := ν)).mono' huC.aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hub x))
  have fi := (integrable_const C (μ := ν)).mono' hfC.aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hfb x))
  have fgi : Integrable (fun x => f x*g x) ν :=
    fi.bdd_mul' hgC.aestronglyMeasurable
      (Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hgb x))
      |>.congr (Eventually.of_forall (fun x => mul_comm _ _))
  let K := (Fintype.card (N → Bool × Bool):ℝ)*((C*C)*(Fintype.card N:ℝ)/4)
  let S := (2*actualSliceDerivativeConstant N C)^2*(Fintype.card N:ℝ)*cycleWeightedRow (2*η) (2*γ) δ/c
  let W := Real.exp (-γ*(min (n+1) (m+1):ℕ)*δ)
  have hSlow : |(∫ x, f x*g x ∂ν)/Z-(∫ x, f x ∂ν)/Z*((∫ x, g x ∂ν)/Z)| ≤
      S*Real.exp (-cycleWeightLog 0 γ δ j) := by
    simpa [f,g,A,D,Z,S,pow_two] using gaussianSliceConditionalMeans_centered_weighted P B h δ η γ c C C
      hη hB hδ hγ hγlt hc hC hC F F hF hF 0 j hSolve hZ
  have hWt : Real.exp (-cycleWeightLog 0 γ δ j) = W := by
    unfold W cycleWeightLog cycleDistFromOrigin
    letI : NeZero j := ⟨Ne.symm hNe⟩
    rw [sub_zero,ZMod.val_neg_of_ne_zero,hJval,show M-(n+1)=m+1 by unfold M; omega]
    congr 1
    ring
  rw [hWt] at hSlow
  have hFastPt (x : X) : |u x-f x*g x| ≤ K*(Real.exp (-2*η*((n+1:ℕ)*δ))+
      Real.exp (-2*η*((m+1:ℕ)*δ))) := by
    have he : (fun σ : I → Bool => D σ*A σ) = (fun σ => A σ*D σ) := funext (fun _ => mul_comm _ _)
    unfold u
    rw [he]
    have hh := gaussianSlice_directCovariance_decay B h δ C C η hC hC F F hF hF hη hB hδ x 0 j hNe
    simp only [sub_zero,hJval,show M-(n+1)=m+1 by unfold M; omega] at hh
    change |gaussianObservableMean B h δ (fun σ => A σ*D σ) x-f x*g x| ≤ _
      at hh
    refine hh.trans ?_
    unfold K
    exact le_of_eq (by ring)
  have hFastAvg : |(∫ x, (u x-f x*g x) ∂ν)/Z| ≤ 2*K*W := by
    rw [abs_div,abs_of_nonneg hZ.le]
    apply (div_le_iff₀ hZ).2
    have hμ := norm_integral_le_of_norm_le_const (μ := ν) (f := fun x => u x-f x*g x)
      (Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hFastPt x))
    have hK : 0 ≤ K := by unfold K; positivity
    let L := Real.exp (-2*η*((n+1:ℕ)*δ))+Real.exp (-2*η*((m+1:ℕ)*δ))
    have hN : Real.exp (-2*η*((n+1:ℕ)*δ)) ≤ W := by
      apply Real.exp_le_exp.mpr
      have H : (↑(min (n+1) (m+1)):ℝ) ≤ (↑(n+1):ℝ) := by exact_mod_cast min_le_left _ _
      nlinarith [mul_nonneg hδ.le (mul_nonneg (sub_nonneg.mpr hγlt.le) (show 0 ≤ (↑(n+1):ℝ) by positivity)),
        mul_nonneg hδ.le (mul_nonneg hγ (sub_nonneg.mpr H))]
    have hM : Real.exp (-2*η*((m+1:ℕ)*δ)) ≤ W := by
      apply Real.exp_le_exp.mpr
      have H : (↑(min (n+1) (m+1)):ℝ) ≤ (↑(m+1):ℝ) := by exact_mod_cast min_le_right _ _
      nlinarith [mul_nonneg hδ.le (mul_nonneg (sub_nonneg.mpr hγlt.le) (show 0 ≤ (↑(m+1):ℝ) by positivity)),
        mul_nonneg hδ.le (mul_nonneg hγ (sub_nonneg.mpr H))]
    have hLL : L ≤ 2*W := by unfold L; linarith
    calc
      _ ≤ K*L*Z := by simpa only [Real.norm_eq_abs,Measure.real,L,Z,Nat.cast_add,Nat.cast_one,neg_mul] using hμ
      _ ≤ K*(2*W)*Z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLL hK) hZ.le
      _ = _ := by ring
  have hSplit :
      (∫ x, u x ∂ν)/Z - (∫ x, g x ∂ν)/Z*((∫ x, f x ∂ν)/Z) =
       (∫ x, (u x-f x*g x) ∂ν)/Z + ((∫ x, f x*g x ∂ν)/Z-
          (∫ x, f x ∂ν)/Z*((∫ x, g x ∂ν)/Z)) := by
    rw [integral_sub ui fgi]
    ring
  rw [hSplit]
  refine (abs_add_le _ _).trans ((add_le_add hFastAvg hSlow).trans ?_)
  unfold K S W
  exact le_of_eq (by ring)

#print axioms actualTrotter_mesh_covariance

set_option maxHeartbeats 1500000 in
theorem actualTFIM_eventual_trotter_decay {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (J : Matrix N N ℝ) (hJ : J.IsHermitian) (B h : N → ℝ)
    (hw : interactionWidth J hJ < leastField B)
    (γ : ℝ) (hγ : 0 ≤ γ) (hg : γ < sharpRate J hJ B)
    (F : (N → Bool) → ℝ) (E : ℝ) :
    ∃ K ≥ 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ n m : ℕ,
       |trotterTraceCovariance (transverseGenerator B) (spatialGenerator J h+E • 1) F δ (n+1) (m+1)| ≤
         K*Real.exp (-γ*(min (n+1) (m+1):ℕ)*δ) := by
  let η := leastField B
  have hη : 0 < η := (interactionWidth_nonneg J hJ).trans_lt hw
  have hS : sharpRate J hJ B ≤ 2*η := by
    have hw0 := interactionWidth_nonneg J hJ
    have hq : η*(η-interactionWidth J hJ) ≤ η^2 := by
      nlinarith [mul_nonneg hη.le hw0]
    change 2*Real.sqrt (η*(η-interactionWidth J hJ)) ≤ 2*η
    have hh := Real.sqrt_le_sqrt hq
    rw [Real.sqrt_sq hη.le] at hh
    linarith
  have hγlt := hg.trans_le hS
  obtain ⟨ε,hε,c,hc,P,hQ,hPQ,hQP,hSolve⟩ := actualTFIM_regularizedScalarGradient J hJ B h hw γ hγ hg
  let Λ := ε-interactionMin J hJ
  let Q := J+Λ • (1 : Matrix N N ℝ)
  have hQT : Qᵀ = Q := by
    have hJT : Jᵀ = J := by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose] using hJ.eq
    simp [Q,hJT]
  have hPT : Pᵀ=P := by
    have hTP : Q*Pᵀ = 1 := by
      have hPQ0 : P*Q = 1 := hPQ
      rw [← hQT, ← Matrix.transpose_mul, hPQ0, Matrix.transpose_one]
    calc
      Pᵀ = (P*Q)*Pᵀ := by rw [hPQ, one_mul]
      _ = P*(Q*Pᵀ) := Matrix.mul_assoc _ _ _
      _ = P := by rw [hTP, mul_one]
  let C := ∑ a, |F a|
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hF (a) : |F a| ≤ C := Finset.single_le_sum (fun j _ => abs_nonneg (F j)) (Finset.mem_univ a)
  let R0 := 4*(2*η)/(4*(2*η)^2-(2*γ)^2)
  have hR0 : 0 ≤ R0 := by
    have hDen : 0 < 4*(2*η)^2-(2*γ)^2 := by
      nlinarith [mul_pos (show 0 < 2*η-γ by linarith) (show 0 < 2*η+γ by linarith)]
    unfold R0
    positivity
  have hR : ∀ᶠ δ in 𝓝[>] (0:ℝ), cycleWeightedRow (2*η) (2*γ) δ ≤ R0+1 := by
    have H := cycleWeightedRow_limit (2*η) (2*γ) (by positivity) (by positivity) (by linarith)
    change Tendsto (cycleWeightedRow (2*η) (2*γ)) (𝓝[>] 0) (𝓝 R0) at H
    filter_upwards [Metric.tendsto_nhds.mp H 1 zero_lt_one] with δ hd
    rw [Real.dist_eq,abs_lt] at hd
    linarith [hd.2]
  let Kf := (Fintype.card (N → Bool × Bool) : ℝ)*(C*C)*(Fintype.card N:ℝ)/2
  let Ks := (2*actualSliceDerivativeConstant N C)^2*(Fintype.card N:ℝ)
  let K := Kf + Ks*(R0+1)/c
  have hKs : 0 ≤ Ks := by unfold Ks; positivity
  refine ⟨K,by unfold K Kf; positivity,?_⟩
  filter_upwards [hSolve,hR,(self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))] with δ hA hRow hδ
  intro n m
  let M := (n+1)+(m+1)
  have hM : 1 < M := by unfold M; omega
  have hFin : IsFiniteMeasure (gibbsMeasure volume (finiteTFIMGaussianPotential (M := M) P B h δ)) := by
    obtain ⟨P',hP'Q,hQP',hFin⟩ := finiteTFIMGaussianPotential_finiteMass (M := M) J hJ ε hε B h δ
    have hP' : P=P' := by
      change Q*P'=1 at hQP'
      calc
        P = P*(Q*P') := by rw [hQP',mul_one]
        _ = P' := by rw [← Matrix.mul_assoc,show P*Q=1 from hPQ,one_mul]
    rwa [hP']
  have hI := actualQuadratic_integrable_shift (M := M) J P hJ ε hε hPQ
  have H := actualTrotter_mesh_covariance J P B h η γ c δ Λ E C hη (leastField_le B)
    hδ hγ hγlt hc hC hPT hPQ F hF n m hI hFin (fun s hs => hA M hM 0 s hs)
  refine H.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRow hKs) hc.le) Kf

#print axioms actualTFIM_eventual_trotter_decay
end SignedTFIM
