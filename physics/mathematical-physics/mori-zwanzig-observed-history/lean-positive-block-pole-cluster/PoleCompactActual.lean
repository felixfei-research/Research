import PoleCompact
noncomputable section
namespace MZPoleCluster
open Set Filter Metric Complex Function MeasureTheory Matrix
open scoped BigOperators Topology Matrix.Norms.L2Operator ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "Mat" => Matrix I I ℂ

theorem actual_no_spurious_compact (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcont : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (M γ Λ : ℝ) (hM : 0≤M) (hγ : 0<γ) (hΛ : 0≤Λ)
    (hd : ∀ t≥0, ‖compressedMatrix U J t‖≤M*Real.exp (-γ*t))
    (lip : ∀ x≥0, ∀ y≥0, ‖compressedMatrix U J x-compressedMatrix U J y‖ ≤ Λ*|x-y|)
    (K : Set ℂ) (hK : IsCompact K) (hRe : ∀ z∈K,-γ/4<z.re)
    (hn : ∀ z∈K, (MZResidue.actualG U J z).det≠0) :
    ∃ δ>0, ∃ T₀>0, ∀ (N : ℕ) (h : ℝ), 0<h → h≤δ → T₀≤(N:ℝ)*h →
      ∀ z∈K, (MZBlockBias.actualBlockResolvent (compressedMatrix U J) z N h).det≠0 := by
  let F := MZResidue.actualG U J
  let C := compressedMatrix U J
  let W := (fun x : ℂ × ℂ => x.1+x.2) '' (K ×ˢ closedBall (0:ℂ) (γ/4))
  have hW : IsCompact W := (hK.prod (isCompact_closedBall _ _)).image (continuous_fst.add continuous_snd)
  have hKW : K⊆W := fun z hz => ⟨(z,0),⟨hz,mem_closedBall_self (by positivity)⟩,add_zero z⟩
  have hWR (z : ℂ) (hz : z∈W) : -γ<z.re := by
    obtain ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩ := hz
    have hbn : ‖b‖≤γ/4 := by simpa [mem_closedBall,dist_eq_norm] using hb
    have H := (abs_le.mp ((Complex.abs_re_le_norm b).trans hbn)).1
    dsimp
    linarith [hRe a ha]
  have hFW : ContinuousOn F W := (matrix_analyticOnNhd_from_entries
    (fun z hz => actual_entries_analytic U J hcont M γ hM hd z (hWR z hz))).continuousOn
  obtain ⟨ε,hε,Hdet⟩ := no_spurious_uniform K hK F (hFW.mono hKW) hn
  obtain ⟨η,hη,Hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hW.uniformContinuousOn_of_continuous hFW) (ε/2) (by positivity)
  obtain ⟨A,hA,δ,hδ,HB⟩ := MZBlockBias.compact_exact_block_frequency_bias C M γ Λ hM hγ hΛ hd lip K hK hRe
  have hC := (LipschitzOnWith.of_dist_le_mul (K:=⟨Λ,hΛ⟩) (s:=Ici (0:ℝ)) (f:=C) (by
    intro x hx y hy
    rw [dist_eq_norm,Real.dist_eq]
    exact lip x hx y hy)).continuousOn
  let d := min δ ((ε/(8*A))^2)
  let T₀ := max 1 (max (4/γ) (max (2/η) (1+8*A/ε)))
  refine ⟨d,lt_min hδ (by positivity),T₀,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro N h hh hdT hT
  let T := (N:ℝ)*h
  have ht1 : 1≤T := (le_max_left ..).trans hT
  have ht : 0<T := zero_lt_one.trans_le ht1
  have hγT : 4/γ≤T := (le_max_left ..).trans ((le_max_right ..).trans hT)
  have hηT : 2/η≤T := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hT))
  have hAT : 1+8*A/ε≤T := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hT))
  have hiγ : 1/T≤γ/4 := by
    rw [div_le_iff₀ ht]
    have q := (div_le_iff₀ hγ).mp hγT
    linarith
  have hiη : 1/T<η := by
    rw [div_lt_iff₀ ht]
    have q := (div_le_iff₀ hη).mp hηT
    nlinarith
  have hiA : A*(1/T^2)≤ε/8 := by
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    have q : 8*A≤T*ε := by
      have := (div_le_iff₀ hε).mp (show 8*A/ε≤T by linarith)
      linarith
    nlinarith [mul_nonneg (mul_nonneg hε.le ht.le) (sub_nonneg.mpr ht1)]
  have hsA : A*Real.sqrt h≤ε/8 := by
    have q := Real.sqrt_le_sqrt (hdT.trans (min_le_right ..))
    rw [Real.sqrt_sq (by positivity)] at q
    calc
      _ ≤ A*(ε/(8*A)) := mul_le_mul_of_nonneg_left q hA.le
      _ = ε/8 := by field_simp
  apply Hdet
  intro z hz
  let w := z+((1/T:ℝ):ℂ)
  have hdist : dist w z=1/T := by
    rw [dist_eq_norm,show w-z=((1/T:ℝ):ℂ) by simp [w],Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hw : w∈W := ⟨(z,((1/T:ℝ):ℂ)),⟨hz,by
      simpa [mem_closedBall,dist_eq_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] using hiγ⟩,rfl⟩
  have e₂ : ‖F w-F z‖<ε/2 := by
    exact (by simpa [dist_eq_norm] using Hu w hw z (hKW hz) (hdist ▸ hiη))
  have e₁ := HB z hz N h hh (hdT.trans (min_le_left ..)) ht1
  rw [actual_integral_matrix U J C rfl hC M γ hM hd _ (hWR w hw)] at e₁
  change ‖MZBlockBias.actualBlockResolvent C z N h-F w‖≤_ at e₁
  have et : ‖MZBlockBias.actualBlockResolvent C z N h-F z‖ ≤
      A*(1/T^2+Real.sqrt h)+ε/2 := by
    rw [show MZBlockBias.actualBlockResolvent C z N h-F z =
      (MZBlockBias.actualBlockResolvent C z N h-F w)+(F w-F z) by abel]
    exact (norm_add_le _ _).trans (add_le_add e₁ e₂.le)
  exact et.trans_lt (by linarith [mul_add A (1/T^2) (Real.sqrt h)])

#print axioms actual_no_spurious_compact
end MZPoleCluster
