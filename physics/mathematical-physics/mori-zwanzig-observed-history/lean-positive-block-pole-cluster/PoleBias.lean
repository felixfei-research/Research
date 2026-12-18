import PoleLocalActual

noncomputable section
namespace MZPoleCluster
open Set Filter Metric Complex Function MeasureTheory Matrix Finset
open scoped BigOperators Topology Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "Mat" => Matrix I I ℂ

theorem block_entry_analytic (C : ℝ→Mat) (N : ℕ) (h : ℝ) (z : ℂ) (hz : 1+(h:ℂ)*z≠0)
    (i j : I) : AnalyticAt ℂ (fun w => MZBlockBias.actualBlockResolvent C w N h i j) z := by
  have A : AnalyticAt ℂ (fun w : ℂ => 1+(h:ℂ)*w) z :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  unfold MZBlockBias.actualBlockResolvent
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  apply AnalyticAt.mul (analyticAt_const.div A hz)
  apply Finset.analyticAt_fun_sum
  intro k _
  exact (analyticAt_const.mul ((A.inv hz).pow _)).mul analyticAt_const

theorem actual_shift_bias (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (M γ Λ : ℝ) (hM : 0≤M) (hγ : 0<γ) (hΛ : 0≤Λ)
    (hd : ∀ t≥0, ‖compressedMatrix U J t‖≤M*Real.exp (-γ*t))
    (lip : ∀ x≥0, ∀ y≥0, ‖compressedMatrix U J x-compressedMatrix U J y‖ ≤ Λ*|x-y|)
    (ω : ℝ) (r : ℝ) (hr : 0<r) (hr₁ : r≤1) (hγr : 4*r<γ) :
    let z₀ := (ω:ℂ)*Complex.I
    let F := fun s : ℂ => MZResidue.actualG U J (z₀+s)
    let G := fun (N : ℕ) (h : ℝ) (s : ℂ) =>
      MZBlockBias.actualBlockResolvent (compressedMatrix U J) (z₀+s-((1/((N:ℝ)*h):ℝ):ℂ)) N h
    ∃ A>0, ∃ δ>0, ∀ (N : ℕ) (h : ℝ), 0<h → h≤δ → 2/r≤(N:ℝ)*h →
      (∀ s∈closedBall 0 (r/2), ‖G N h s-F s‖≤A*(1/((N:ℝ)*h)^2+Real.sqrt h)) ∧
      (∀ s∈closedBall 0 (r/2), ∀ i j, AnalyticAt ℂ (fun w => G N h w i j) s) := by
  let z₀ : ℂ := (ω:ℂ)*Complex.I
  let C := compressedMatrix U J
  have hre : z₀.re=0 := by simp [z₀,Complex.mul_re]
  have hC : ContinuousOn C (Ici 0) := by
    apply (LipschitzOnWith.of_dist_le_mul (K:=⟨Λ,hΛ⟩) (s:=Ici (0:ℝ)) (f:=C) ?_).continuousOn
    intro x hx y hy
    rw [dist_eq_norm,Real.dist_eq]
    exact lip x hx y hy
  have S (z : ℂ) (hz : z∈closedBall z₀ r) : -γ/4<z.re := by
    rw [mem_closedBall,dist_eq_norm] at hz
    have HH := Complex.abs_re_le_norm (z-z₀)
    rw [Complex.sub_re,hre,sub_zero] at HH
    have hh := (abs_le.mp (HH.trans hz)).1
    linarith
  obtain ⟨A,hA,δ,hδ,HB⟩ := MZBlockBias.compact_exact_block_frequency_bias C M γ Λ hM hγ hΛ hd lip
    (closedBall z₀ r) (isCompact_closedBall _ _) S
  let D := min δ (1/(2*(‖z₀‖+r+1)))
  have dp : 0<D := lt_min hδ (by positivity)
  refine ⟨A,hA,D,dp,?_⟩
  intro N h hh hD hT
  let T := (N:ℝ)*h
  have hT0 : 0<T := (by positivity : (0:ℝ)<2/r).trans_le hT
  have hT1 : 1≤T := by
    have H : (2:ℝ) ≤ 2/r := (le_div_iff₀ hr).mpr (by linarith)
    linarith
  have RI : 1/T≤r/2 := by
    apply (div_le_iff₀ hT0).mpr
    have K := (div_le_iff₀ hr).mp hT
    nlinarith
  have V (s : ℂ) (hs : s∈closedBall 0 (r/2)) :
      z₀+s-((1/T:ℝ):ℂ) ∈ closedBall z₀ r := by
    rw [mem_closedBall,dist_eq_norm,sub_zero] at hs
    rw [mem_closedBall,dist_eq_norm]
    have J : z₀+s-((1/T:ℝ):ℂ)-z₀ = s-((1/T:ℝ):ℂ) := by ring
    rw [J]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith
  constructor
  · intro s hs
    let z := z₀+s-((1/T:ℝ):ℂ)
    have W := HB z (V s hs) N h hh (hD.trans (min_le_left ..)) hT1
    have shiftEq : z+((1/T:ℝ):ℂ)=z₀+s := by unfold z; ring
    have Hre : -γ<(z₀+s).re := by
      have K := S z (V s hs)
      have P : (z₀+s).re = z.re + 1/T := by rw [← shiftEq,Complex.add_re,Complex.ofReal_re]
      linarith [show 0≤1/T by positivity]
    change ‖MZBlockBias.actualBlockResolvent C z N h-MZResidue.actualG U J (z₀+s)‖≤_
    rw [show z+((1/((N:ℝ)*h):ℝ):ℂ)=z₀+s from shiftEq,
      actual_integral_matrix U J C rfl hC M γ hM hd _ Hre] at W
    exact W
  · intro s hs i j
    let z := z₀+s-((1/T:ℝ):ℂ)
    have zB : ‖z‖≤‖z₀‖+r := by
      have H := V s hs
      rw [mem_closedBall,dist_eq_norm] at H
      exact (norm_le_norm_add_norm_sub z₀ z).trans (by rw [norm_sub_rev]; linarith)
    have hB : h≤1/(2*(‖z₀‖+r+1)) := hD.trans (min_le_right ..)
    have Hn : ‖(h:ℂ)*z‖<1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
      have P := (le_div_iff₀ (by positivity : (0:ℝ)<2*(‖z₀‖+r+1))).mp hB
      have Q := mul_le_mul_of_nonneg_left zB hh.le
      nlinarith
    have H0 : 1+(h:ℂ)*z≠0 := by
      intro H
      have Q : (h:ℂ)*z = -1 := by linear_combination H
      simp [Q] at Hn
    have ha : AnalyticAt ℂ (fun w : ℂ => z₀+w-((1/T:ℝ):ℂ)) s :=
      (analyticAt_const.add analyticAt_id).sub analyticAt_const
    exact AnalyticAt.comp (f := fun w : ℂ => z₀+w-((1/T:ℝ):ℂ)) (block_entry_analytic C N h z H0 i j) ha

#print axioms actual_shift_bias
end MZPoleCluster
