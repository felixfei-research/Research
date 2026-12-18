import PoleInverseResidues
noncomputable section
namespace MZPoleCluster
open Set Filter Metric Complex Function MeasureTheory Matrix
open scoped BigOperators Topology Matrix.Norms.L2Operator Real ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "Mat" => Matrix I I ℂ

theorem actual_cluster_residues (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcont : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v) (h0 : ∀ v,U 0 v=v)
    (M γ Λ : ℝ) (hM : 0≤M) (hγ : 0<γ) (hΛ : 0≤Λ)
    (hd : ∀ t≥0, ‖compressedMatrix U J t‖≤M*Real.exp (-γ*t))
    (lip : ∀ x≥0, ∀ y≥0, ‖compressedMatrix U J x-compressedMatrix U J y‖ ≤ Λ*|x-y|)
    (ω : ℝ) (hs : (MZResidue.actualG U J ((ω:ℂ)*Complex.I)).det=0) :
    let z₀ := (ω:ℂ)*Complex.I
    let F := fun s : ℂ => MZResidue.actualG U J (z₀+s)
    let G := fun (N : ℕ) (h : ℝ) (s : ℂ) =>
      MZBlockBias.actualBlockResolvent (compressedMatrix U J) (z₀+s-((1/((N:ℝ)*h):ℝ):ℂ)) N h
    ∃ (B : ℂ→Mat) (r D C δ T₀ : ℝ),
      AnalyticOnNhd ℂ B (closedBall 0 r) ∧ B 0≠0 ∧ (B 0).PosSemidef ∧
      (∀ s, 0<‖s‖ → ‖s‖≤r → B s=s • (F s)⁻¹) ∧
      0<r ∧ 0<D ∧ 0<C ∧ 0<δ ∧ 0<T₀ ∧
      analyticOrderAt (fun s => (F s).det) 0 =
        (Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B 0))) : ℕ∞) ∧
      (∀ (N : ℕ) (h : ℝ), 0<h → h≤δ → T₀≤(N:ℝ)*h →
        let e := 1/((N:ℝ)*h)^2+Real.sqrt h
        zeroCount (fun s => (G N h s).det) 0 (D*e) = Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B 0))) ∧
        (∀ s, D*e≤‖s‖ → ‖s‖≤r → (G N h s).det≠0) ∧
        ∃ (S : Finset ℂ) (n : ℂ→ℕ) (v : ℂ→ℕ→Mat),
          (∀ z, z∈S ↔ z∈ball 0 r ∧ (G N h z).det=0) ∧
          (∀ z∈S, ∃ b : ℂ→Mat, AnalyticAt ℂ b z ∧
            ∀ᶠ w in 𝓝[≠] z, (G N h w)⁻¹ = principalPart z (n z) (v z) w + b w) ∧
          ‖(∑ a ∈ S, if n a=0 then 0 else v a (n a-1))-B 0‖≤C*e) := by
  let z₀ : ℂ := (ω:ℂ)*Complex.I
  let F := fun s : ℂ => MZResidue.actualG U J (z₀+s)
  let G := fun (N : ℕ) (h : ℝ) (s : ℂ) =>
      MZBlockBias.actualBlockResolvent (compressedMatrix U J) (z₀+s-((1/((N:ℝ)*h):ℝ):ℂ)) N h
  obtain ⟨B,k,d,hB,hBn,hBp,hk,hdp,hdg,hrange,horder,hlocal⟩ :=
    actual_local_pole_chart U J hcont hc hu h0 M γ hM hγ hd ω hs
  obtain ⟨p,hp,hpB⟩ := Metric.mem_nhds_iff.mp hB.eventually_analyticAt
  let r₁ := min p (min d (1/2))
  let r := r₁/2
  have hr₁ : 0<r₁ := lt_min hp (lt_min hdp (by norm_num))
  have hr : 0<r := by positivity
  have hrd : r₁≤d := (min_le_right ..).trans (min_le_left ..)
  have hrone : r₁≤1 := (min_le_right ..).trans ((min_le_right ..).trans (by norm_num))
  have hrg : 4*r₁<γ := by linarith
  have hBA : AnalyticOnNhd ℂ B (closedBall 0 r) := by
    intro z hz
    exact hpB (lt_of_le_of_lt (mem_closedBall.mp hz) (by
      have hh : r₁≤p := min_le_left ..
      dsimp [r]
      linarith))
  have bridge (s : ℂ) (h : 0<‖s‖) (h' : ‖s‖≤r) :=
    hlocal s h (show ‖s‖≤d by dsimp [r] at h'; linarith)
  obtain ⟨A,hA,δ,hδ,HB⟩ := actual_shift_bias U J M γ Λ hM hγ hΛ hd lip ω r₁ hr₁ hrone hrg
  have hre : z₀.re=0 := by simp [z₀,Complex.mul_re]
  have hFA (s : ℂ) (hs : s∈closedBall 0 r) (i j : I) :
      AnalyticAt ℂ (fun w => F w i j) s := by
    have hn : ‖s‖≤r := by simpa [mem_closedBall,dist_eq_norm] using hs
    have hsre := (abs_le.mp ((Complex.abs_re_le_norm s).trans hn)).1
    have haa := actual_entries_analytic U J hcont M γ hM hd (z₀+s)
      (by rw [Complex.add_re,hre,zero_add]; dsimp [r] at hsre; linarith) i j
    exact AnalyticAt.comp (f := fun w : ℂ => z₀+w) haa (analyticAt_const.add analyticAt_id)
  let K := k/r
  have hK : 0<K := by positivity
  let Q := ‖(2 * π * Complex.I : ℂ)⁻¹‖ * (2*π*r*(2*K^2*A))
  have hQ : 0<Q := by
    have : (2 * π * Complex.I : ℂ)≠0 := by simp [Real.pi_ne_zero,Complex.I_ne_zero]
    exact mul_pos (norm_pos_iff.mpr (inv_ne_zero this)) (by positivity)
  let L := 2*k*A
  have hL : 0<L := by positivity
  let δ' := min δ ((r/(4*L))^2)
  have hd' : 0<δ' := lt_min hδ (by positivity)
  let T' := max (2/r₁) (max 1 (1+4*L/r))
  have ht' : 0<T' := (show 0<2/r₁ by positivity).trans_le (le_max_left ..)
  refine ⟨B,r,L,Q,δ',T',hBA,hBn,hBp,fun s h h' => (bridge s h h').2.1,
    hr,hL,hQ,hd',ht',horder,?_⟩
  intro N h hh hhδ hT
  let T := (N:ℝ)*h
  let e := 1/T^2+Real.sqrt h
  change zeroCount (fun s => (G N h s).det) 0 (L*e) = _ ∧ _ 
  have hTbase : 2/r₁≤T := (le_max_left ..).trans hT
  have hTlarge : 1+4*L/r≤T := (le_max_right ..).trans ((le_max_right ..).trans hT)
  have hT1 : 1≤T := (le_max_left ..).trans ((le_max_right ..).trans hT)
  have hTp : 0<T := zero_lt_one.trans_le hT1
  have hhδbase : h≤δ := hhδ.trans (min_le_left ..)
  have h1 : L*(1/T^2)≤r/4 := by
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    have k : 4*L≤T*r := by
      have := (div_le_iff₀ hr).mp (show 4*L/r≤T by linarith)
      linarith
    nlinarith [mul_nonneg (mul_nonneg hr.le hTp.le) (sub_nonneg.mpr hT1)]
  have h2 : L*Real.sqrt h≤r/4 := by
    have q := Real.sqrt_le_sqrt (hhδ.trans (min_le_right ..))
    rw [Real.sqrt_sq (by positivity)] at q
    calc
      _ ≤ L*(r/(4*L)) := mul_le_mul_of_nonneg_left q hL.le
      _ = r/4 := by field_simp
  have he : L*e≤r := by
    unfold e
    rw [mul_add]
    linarith
  obtain ⟨herror,hgan⟩ := HB N h hh hhδbase hTbase
  have heq : L*e = 2*k*(A*e) := by unfold L; ring
  rw [heq] at he ⊢
  obtain ⟨zeroes,ann⟩ := cluster_from_uniform_error F (G N h) r k (A*e) hr hk
    (by unfold e; positivity) he hFA hgan herror
    (fun s hs ht => ⟨(bridge s hs ht).1,(bridge s hs ht).2.2⟩) _ horder
  have hsphere (z : ℂ) (hz : z∈sphere 0 r) : ‖z‖=r := by simpa [mem_sphere,dist_eq_norm] using hz
  have hgdet (z : ℂ) (hz : z∈sphere 0 r) : (G N h z).det≠0 := by
    rw [← hsphere z hz] at he
    exact ann z he (hsphere z hz).le
  obtain ⟨S,n,v,hS,hv,hinteg⟩ := inverse_residue_sum (G N h) 0 r hr hgan hgdet
  refine ⟨zeroes,ann,S,n,v,hS,hv,?_⟩
  have hFinv (z : ℂ) (hz : z∈sphere 0 r) :
      (F z).det≠0 ∧ ‖(F z)⁻¹‖≤K :=
    ⟨(bridge z (hsphere z hz ▸ hr) (hsphere z hz).le).1,
      by simpa [K,hsphere z hz] using (bridge z (hsphere z hz ▸ hr) (hsphere z hz).le).2.2⟩
  have hIA (J : ℂ→Mat) (hj : ∀ z∈closedBall 0 r, ∀ i j, AnalyticAt ℂ (fun w => J w i j) z)
      (hdj : ∀ z∈sphere 0 r, (J z).det≠0) : CircleIntegrable (fun z => (J z)⁻¹) 0 r := by
    apply ContinuousOn.circleIntegrable (hR:=hr.le)
    intro z hz
    rw [show (fun w => (J w)⁻¹) = fun w => ((J w).det)⁻¹ • (J w).adjugate by
      funext w; rw [Matrix.inv_def,Ring.inverse_eq_inv]]
    have adj := matrix_analyticOnNhd_from_entries
      (fun w hw i j => MZResidue.analytic_adjugate (hj w hw) i j) z (sphere_subset_closedBall hz)
    exact (((analytic_det_entries (hj z (sphere_subset_closedBall hz))).fun_inv (hdj z hz)).smul adj).continuousAt.continuousWithinAt
  have hsm : K*(A*e)≤1/2 := by
    rw [show K*(A*e)= (2*k*(A*e))/(2*r) by dsimp [K]; field_simp,div_le_iff₀ (by positivity)]
    linarith
  have hdiff := cluster_contour_difference_bound F (G N h) r K (A*e) hr hK.le
    (by unfold e; positivity) hsm
    (fun z hz => ⟨(hFinv z hz).1,(hFinv z hz).2,herror z (sphere_subset_closedBall hz)⟩)
    (hIA F hFA (fun z hz => (hFinv z hz).1)) (hIA _ hgan hgdet)
  have hE := exact_cluster_contour F B r hr hBA
    (fun z hz => (bridge z (hsphere z hz ▸ hr) (hsphere z hz).le).2.1)
  have hG : clusterContour (G N h) r = ∑ a ∈ S, if n a=0 then 0 else v a (n a-1) := by
    unfold clusterContour
    rw [hinteg,inv_smul_smul₀]
    simp [Real.pi_ne_zero,Complex.I_ne_zero]
  rw [hE,hG] at hdiff
  exact hdiff.trans_eq (by dsimp [Q]; ring)

#print axioms actual_cluster_residues
end MZPoleCluster
