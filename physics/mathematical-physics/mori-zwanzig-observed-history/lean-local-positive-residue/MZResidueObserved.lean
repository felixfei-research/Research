import MZResidueLocal
import MZResidueLaplace
import MZResidueSemigroup
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Matrix Filter Set MeasureTheory
open scoped Topology BigOperators Matrix.Norms.Elementwise ComplexOrder
namespace MZResidue

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "E" => EuclideanSpace ℂ I

noncomputable def e (i : I) : E := EuclideanSpace.basisFun I ℂ i

noncomputable def compressedEntry (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (i j : I) (t : ℝ) : ℂ := inner ℂ (J (e i)) (U t (J (e j)))

noncomputable def actualG (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (z : ℂ) : Matrix I I ℂ := Matrix.of fun i j => laplace (compressedEntry U J i j) z

theorem e_expansion (v : E) : (∑ i,v i • e i) = v := by
  exact (EuclideanSpace.basisFun I ℂ).sum_repr v

theorem actualG_entry_action (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcont : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hcontract : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (z : ℂ) (hz : 0<z.re) (v : E) (i : I) :
    (actualG U J z).toEuclideanLin v i = inner ℂ (J (e i)) (semigroupLaplace U z (J v)) := by
  have hb (j : I) :
      (actualG U J z) i j = inner ℂ (J (e i)) (semigroupLaplace U z (J (e j))) := by
    change (∫ t in Ioi (0:ℝ), Complex.exp (-z*(t:ℂ))*inner ℂ (J (e i)) (U t (J (e j)))) = _
    change _ = innerSL ℂ (J (e i)) (semigroupLaplace U z (J (e j)))
    rw [semigroupLaplace,← (innerSL ℂ (J (e i))).integral_comp_comm
      (laplace_integrable U hcont hcontract z hz (J (e j)))]
    simp [inner_smul_right,smul_eq_mul]
  rw [Matrix.toEuclideanLin_apply]
  change (∑ j,(actualG U J z) i j*v j) = _
  simp_rw [hb]
  conv_rhs => rw [← e_expansion v, map_sum]
  have hLin : semigroupLaplace U z (∑ j,J (v j • e j)) =
      ∑ j,v j • semigroupLaplace U z (J (e j)) := by
    simp only [semigroupLaplace,map_smul,map_sum,Finset.smul_sum]
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro j _
      simp_rw [smul_comm (Complex.exp (-z*(_ : ℂ))) (v j)]
      exact integral_smul _ _
    · intro j _
      have h := (laplace_integrable U hcont hcontract z hz (J (e j))).smul (v j)
      convert h using 1
      funext s
      apply smul_comm
  rw [hLin,inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_right,mul_comm]

theorem actualG_action_pair (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcont : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hcontract : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (z : ℂ) (hz : 0<z.re) (w v : E) :
    inner ℂ w ((actualG U J z).toEuclideanLin v) =
      inner ℂ (J w) (semigroupLaplace U z (J v)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i, (actualG U J z).toEuclideanLin v i * star (w i)) = _
  simp_rw [actualG_entry_action U J hcont hcontract z hz]
  conv_rhs => rw [←e_expansion w,map_sum,sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,inner_smul_left,mul_comm]
  rfl

/-- Injectivity of the full Laplace transform, without a generator domain
hypothesis on the preparation. This uses the exact shifted-integral identity. -/
theorem semigroupLaplace_injective_at_zero (U : ℝ → H →L[ℂ] H)
    (hcont : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (z : ℂ) (hz : 0<z.re) (v : H)
    (hv : semigroupLaplace U z v=0) : v=0 := by
  let F := fun t : ℝ => Complex.exp (-z*(t:ℂ)) • U t v
  have hFc : ContinuousOn F (Ici 0) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.smul (hcont v)
  have h := intervalIntegral.integral_hasDerivWithinAt_right
    (a := (0:ℝ)) (b := 0) (s := Ici (0:ℝ)) (t := Ioi 0)
    (by simp [intervalIntegrable_iff])
    (⟨Ioi 0,self_mem_nhdsWithin,(hFc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩)
    ((hFc 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self)
  have hz' (t : ℝ) (ht : 0≤t) : (∫ s in (0:ℝ)..t,F s)=0 := by
    have H := semigroupLaplace_tail U hcont hc hu z hz v t ht
    simpa [F,hv] using H
  have hder : HasDerivWithinAt (fun _ : ℝ => (0:H)) (F 0) (Ici 0) 0 :=
    h.congr (fun t ht => (hz' t ht).symm) (hz' 0 le_rfl).symm
  have he : derivWithin (fun _ : ℝ => (0:H)) (Ici (0:ℝ)) 0 = 0 := by simp
  rw [hder.derivWithin (uniqueDiffWithinAt_Ici (0:ℝ))] at he
  simpa [F,h0] using he

theorem complex_inner_re_swap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x y : V) : (inner ℂ x y).re=(inner ℂ y x).re := by
  exact inner_re_symm (𝕜 := ℂ) x y

theorem actualG_right_invertible (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcont : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (z : ℂ) (hz : 0<z.re) : (actualG U J z).det≠0 := by
  apply ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp ?_)).ne_zero
  refine (LinearMap.ker_eq_bot.mp ?_ : Function.Injective (actualG U J z).mulVecLin)
  rw [LinearMap.ker_eq_bot']
  intro a ha
  let v := WithLp.toLp 2 a
  have hact : (actualG U J z).toEuclideanLin v=0 := by
    simpa [v,Matrix.toEuclideanLin_apply_piLp_toLp,ha]
  have he := semigroupLaplace_positive_energy U hcont hc hu h0 z hz (J v)
  have hp := actualG_action_pair U J hcont hc z hz v v
  rw [hact,inner_zero_right] at hp
  have hh : (inner ℂ (semigroupLaplace U z (J v)) (J v)).re=0 := by rw [complex_inner_re_swap,←hp]; rfl
  rw [hh] at he
  have hn : ‖semigroupLaplace U z (J v)‖=0 := by
    have hsq : ‖semigroupLaplace U z (J v)‖^2 ≤ 0 := by
      apply nonpos_of_mul_nonpos_right he hz
    nlinarith [sq_nonneg ‖semigroupLaplace U z (J v)‖, norm_nonneg (semigroupLaplace U z (J v))]
  have hv := semigroupLaplace_injective_at_zero U hcont hc hu h0 z hz (J v) (norm_eq_zero.mp hn)
  have hv0 : v=0 := J.injective (by simpa using hv)
  exact WithLp.toLp_injective 2 (by simpa [v] using hv0)

theorem actualG_inverse_positive (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcont : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (z : ℂ) (hz : 0<z.re) (x : E) :
    0≤(probe x ((actualG U J z)⁻¹)).re := by
  let G := actualG U J z
  let v := ((G)⁻¹).toEuclideanLin x
  have hg : G.toEuclideanLin v = x := by
    apply WithLp.ofLp_injective
    dsimp only [v]
    rw [Matrix.ofLp_toEuclideanLin_apply,Matrix.ofLp_toEuclideanLin_apply,
      Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr
        (actualG_right_invertible U J hcont hc hu h0 z hz)),Matrix.one_mulVec]
  have h := actualG_action_pair U J hcont hc z hz v v
  rw [hg] at h
  have he := semigroupLaplace_positive_energy U hcont hc hu h0 z hz (J v)
  change 0 ≤ (inner ℂ x v).re
  rw [complex_inner_re_swap, h]
  rw [complex_inner_re_swap]
  exact (by positivity : 0≤z.re*‖semigroupLaplace U z (J v)‖^2).trans he

/-- Local claim in Theorem 5: the actual memory symbol associated with
an observed, strongly continuous contraction semigroup has a nonzero
positive residue precisely at a singular imaginary-axis response, with
range equal to the kernel of that response. This is local, not the
time-domain inversion or uniform cutoff part of the theorem. -/
theorem actual_memory_positive_residue (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcont : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (M γ : ℝ) (hM : 0≤M) (hγ : 0<γ)
    (hdecay : ∀ i j t, 0<t → ‖compressedEntry U J i j t‖≤M*Real.exp (-γ*t))
    (ω : ℝ) (singular : (actualG U J ((ω:ℂ)*Complex.I)).det=0)
    (D : Matrix I I ℂ) :
    let z₀ := (ω:ℂ)*Complex.I
    let memory := fun z => ((actualG U J z)⁻¹) - z • (1 : Matrix I I ℂ) + D
    ∃ R : ℂ → Matrix I I ℂ,
      AnalyticAt ℂ R 0 ∧ R 0≠0 ∧ (R 0).PosSemidef ∧
      (∀ᶠ s : ℂ in 𝓝[≠] 0, R s=s • memory (z₀+s)) ∧
      Set.range (R 0).mulVec = {a | actualG U J z₀ *ᵥ a=0} := by
  let z₀ := (ω:ℂ)*Complex.I
  let G := fun s : ℂ => actualG U J (z₀+s)
  have h₀ : z₀.re=0 := by simp [z₀,Complex.mul_re]
  have F (i j : I) : ContinuousOn (compressedEntry U J i j) (Ioi 0) := by
    unfold compressedEntry
    exact continuousOn_const.inner ((hcont (J (e j))).mono Ioi_subset_Ici_self)
  have A (i j : I) : AnalyticAt ℂ (fun z => actualG U J z i j) z₀ := by
    exact laplace_analytic_halfplane (compressedEntry U J i j) M γ (F i j) hM (hdecay i j)
      z₀ (by change -γ<z₀.re; rw [h₀]; linarith)
  have hA (i j : I) : AnalyticAt ℂ (fun s => G s i j) 0 := by
    have hl : AnalyticAt ℂ (fun z => actualG U J z i j) (z₀+0) := by simpa using A i j
    exact hl.comp (analyticAt_const.add analyticAt_id :
      AnalyticAt ℂ (fun s : ℂ => z₀+s) 0)
  have hSing : (G 0).det=0 := by simpa [G] using singular
  have hInv (s : ℂ) (hs : 0<s.re) : (G s).det≠0 :=
    actualG_right_invertible U J hcont hc hu h0 (z₀+s) (by simpa [Complex.add_re,h₀] using hs)
  have hPos (s : ℂ) (hs : 0<s.re) (x : E) : 0≤(probe x ((G s)⁻¹)).re :=
    actualG_inverse_positive U J hcont hc hu h0 (z₀+s) (by simpa [Complex.add_re,h₀] using hs) x
  obtain ⟨R,hR,hNz,hPSD,hP,hRange⟩ := positive_simple_inverse_residue G hA hSing hInv hPos
  let R₁ := fun s : ℂ => R s-s • ((z₀+s) • (1 : Matrix I I ℂ))+s • D
  have hR₁ : R₁ 0=R 0 := by simp [R₁]
  refine ⟨R₁, ?_, hR₁.symm ▸ hNz, hR₁.symm ▸ hPSD, ?_, ?_⟩
  · unfold R₁
    exact (hR.sub (analyticAt_id.smul
      ((analyticAt_const.add analyticAt_id).smul analyticAt_const))).add
      (analyticAt_id.smul analyticAt_const)
  · filter_upwards [hP] with s hs
    dsimp [R₁]
    simp only [hs,smul_add,smul_sub,smul_smul]
    rfl
  · simpa [hR₁,G] using hRange

end MZResidue
