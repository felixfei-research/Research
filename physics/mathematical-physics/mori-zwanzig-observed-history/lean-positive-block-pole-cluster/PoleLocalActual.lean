import PoleObserved

noncomputable section
namespace MZPoleCluster
open Set Filter Metric Complex Function MeasureTheory Matrix
open scoped BigOperators Topology Matrix.Norms.L2Operator ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "Mat" => Matrix I I ℂ

theorem actual_local_pole_chart (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcont : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v) (h0 : ∀ v,U 0 v=v)
    (M γ : ℝ) (hM : 0≤M) (hγ : 0<γ)
    (hd : ∀ t≥0, ‖compressedMatrix U J t‖≤M*Real.exp (-γ*t))
    (ω : ℝ) (hs : (MZResidue.actualG U J ((ω:ℂ)*Complex.I)).det=0) :
    let z₀ : ℂ := (ω:ℂ)*Complex.I
    let F := fun s : ℂ => MZResidue.actualG U J (z₀+s)
    ∃ (B : ℂ→Mat) (k δ : ℝ), AnalyticAt ℂ B 0 ∧ B 0≠0 ∧ (B 0).PosSemidef ∧
      0<k ∧ 0<δ ∧ δ<γ/8 ∧
      LinearMap.range (Matrix.toLin' (B 0)) = LinearMap.ker (Matrix.toLin' (F 0)) ∧
      analyticOrderAt (fun s => (F s).det) 0 =
        (Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B 0))) : ℕ∞) ∧
      (∀ s, 0<‖s‖ → ‖s‖≤δ → (F s).det ≠ 0 ∧ B s=s • (F s)⁻¹ ∧ ‖(F s)⁻¹‖≤k/‖s‖) := by
  let z₀ : ℂ := (ω:ℂ)*Complex.I
  let F := fun s : ℂ => MZResidue.actualG U J (z₀+s)
  have hre : z₀.re=0 := by simp [z₀,Complex.mul_re]
  have ha (i j : I) : AnalyticAt ℂ (fun s => F s i j) 0 := by
    have W := actual_entries_analytic U J hcont M γ hM hd z₀ (by rw [hre]; linarith) i j
    exact (show AnalyticAt ℂ (fun w => MZResidue.actualG U J w i j) (z₀+0) by simpa using W).comp
      (analyticAt_const.add analyticAt_id)
  have hInv (s : ℂ) (h : 0<s.re) : (F s).det≠0 :=
    MZResidue.actualG_right_invertible U J hcont hc hu h0 (z₀+s) (by simpa [Complex.add_re,hre] using h)
  have hPos (s : ℂ) (h : 0<s.re) (x : E) : 0≤(MZResidue.probe x ((F s)⁻¹)).re :=
    MZResidue.actualG_inverse_positive U J hcont hc hu h0 (z₀+s) (by simpa [Complex.add_re,hre] using h) x
  obtain ⟨B,hB,hBn,hBpos,hEq,hRange⟩ :=
    MZResidue.positive_simple_inverse_residue F ha (by simpa [F] using hs) hInv hPos
  have be (i j : I) : AnalyticAt ℂ (fun s => B s i j) 0 := elementwise_entry hB i j
  have hBL : AnalyticAt ℂ B 0 := matrix_analyticOnNhd_from_entries (S:={0}) (by simpa using be) 0 (by simp)
  have rangeEq : LinearMap.range (Matrix.toLin' (B 0)) = LinearMap.ker (Matrix.toLin' (F 0)) := by
    apply SetLike.ext
    intro x
    rw [LinearMap.mem_range,LinearMap.mem_ker]
    change (∃ y, (B 0).mulVec y=x) ↔ (F 0).mulVec x=0
    exact Set.ext_iff.mp hRange x
  have hHor : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0<t := ht
      change (t:ℂ)≠0
      exact_mod_cast ht'.ne'
  have hd0 : ∃ᶠ z in 𝓝 0, (F z).det≠0 := by
    apply (hHor.mono_right nhdsWithin_le_nhds).frequently
    have he : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), (F (t:ℂ)).det≠0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hInv t (by simpa using (show 0<t from ht))
    exact he.frequently
  have hDet : ∀ᶠ s : ℂ in 𝓝[≠] 0, (F s).det≠0 :=
    (analytic_det_entries ha).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun he => hd0 (he.mono (fun _ h => not_not_intro h)))
  have hProd : ∀ᶠ s : ℂ in 𝓝[≠] 0, F s * B s = s • (1:Mat) := by
    filter_upwards [hEq,hDet] with s he hn
    rw [he,Matrix.mul_smul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn)]
  have hFL : AnalyticAt ℂ F 0 := matrix_analyticOnNhd_from_entries (S:={0}) (by simpa using ha) 0 (by simp)
  have targetA : AnalyticAt ℂ (fun s : ℂ => s • (1:Mat)) 0 := analyticAt_id.smul analyticAt_const
  have hP : ∀ᶠ s : ℂ in 𝓝 0, F s * B s = s • (1:Mat) :=
    ((hFL.mul hBL).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE targetA.continuousAt).mp hProd
  have order := determinant_order_from_simple_inverse F B 0 ha be
    (by simpa using hP) rangeEq
  obtain ⟨k,hk,δ₁,hδ₁,H₁⟩ := local_inverse_bounded (F:=F) (B:=B) (z:=0) hBL.continuousAt (by simpa using hEq)
  have H₂ := hDet.and hEq
  change {s | (F s).det≠0 ∧ B s=s • (F s)⁻¹} ∈ 𝓝[≠] (0:ℂ) at H₂
  rw [Metric.mem_nhdsWithin_iff] at H₂
  obtain ⟨δ₂,hδ₂,H₂⟩ := H₂
  let δ := min δ₁ (min (δ₂/2) (γ/16))
  have hδ : 0<δ := lt_min hδ₁ (lt_min (by positivity) (by positivity))
  refine ⟨B,k,δ,hBL,hBn,hBpos,hk,hδ,?_,rangeEq,order,?_⟩
  · have HH : δ≤γ/16 := (min_le_right ..).trans (min_le_right ..)
    linarith
  · intro s hsn hsd
    have hn : s≠0 := norm_pos_iff.mp hsn
    have ht : ‖s‖<δ₂ := by
      have HH : δ≤δ₂/2 := (min_le_right ..).trans (min_le_left ..)
      linarith
    have W := H₂ ⟨by simpa [mem_ball,dist_eq_norm] using ht,hn⟩
    exact ⟨W.1,W.2,by simpa using H₁ s (by simpa using hsn) (by simpa using hsd.trans (min_le_left δ₁ _))⟩

#print axioms actual_local_pole_chart
end MZPoleCluster
