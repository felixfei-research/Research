import MZStripObserved

open Set Filter Matrix
open scoped Topology Matrix.Norms.Elementwise BigOperators ComplexOrder
namespace MZResidue
set_option maxHeartbeats 600000

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

theorem analytic_actual_inverse {G : ℂ → Mat} {x : ℂ}
    (hG : ∀ i j, AnalyticAt ℂ (fun z => G z i j) x) (hdet : (G x).det≠0) :
    AnalyticAt ℂ (fun z => (G z)⁻¹) x := by
  have h := (analytic_det hG).fun_inv hdet
  have he : (fun z => (G z)⁻¹) = fun z => ((G z).det)⁻¹ • (G z).adjugate := by
    funext z
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
  rw [he]
  exact h.smul (AnalyticAt.pi (fun i => AnalyticAt.pi (fun j => analytic_adjugate hG i j)))

theorem analytic_remove_local {F R : ℂ → Mat} {p : ℂ}
    (hra : AnalyticAt ℂ R 0)
    (hR : ∀ᶠ s : ℂ in 𝓝[≠] 0,R s=s • F (p+s)) :
    ∃ B : ℂ → Mat, AnalyticAt ℂ B p ∧
      ∀ᶠ z : ℂ in 𝓝[≠] p,B z = F z-(z-p)⁻¹ • R 0 := by
  let H := fun s : ℂ => R s - R 0
  have hH : AnalyticAt ℂ H 0 := hra.sub analyticAt_const
  have ho : (1:ℕ∞) ≤ analyticOrderAt H 0 := ENat.one_le_iff_ne_zero.mpr
    (analyticOrderAt_ne_zero.mpr ⟨hH,sub_self _⟩)
  obtain ⟨Q,hQa,hQ⟩ := (natCast_le_analyticOrderAt hH (n := 1)).mp (by simpa using ho)
  let B := fun z : ℂ => Q (z-p)
  have hb : AnalyticAt ℂ B p := by
    have h : AnalyticAt ℂ Q (p-p) := by simpa using hQa
    exact h.comp (f := fun z : ℂ => z-p) (analyticAt_id.sub analyticAt_const)
  refine ⟨B,hb,?_⟩
  have hs : Tendsto (fun z : ℂ => z-p) (𝓝[≠] p) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,?_⟩
    · have ht := (continuous_id.sub (continuous_const (y := p))).continuousWithinAt
        (s := ({p}ᶜ : Set ℂ)) (x := p)
      simpa using ht.tendsto
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact sub_ne_zero.mpr hz
  filter_upwards [hs.eventually hR, hs.eventually (hQ.filter_mono nhdsWithin_le_nhds),
      self_mem_nhdsWithin] with z h1 h2 hz
  let s := z-p
  have hsp : p+s=z := by dsimp [s]; ring
  have hne : s≠0 := sub_ne_zero.mpr hz
  change R s = s • F (p+s) at h1
  rw [hsp] at h1
  change R s-R 0=(s-0)^1 • Q s at h2
  rw [sub_zero,pow_one,h1] at h2
  have he := congrArg (fun A : Mat => s⁻¹ • A) h2
  simp only [smul_sub,smul_smul,inv_mul_cancel₀ hne,one_smul] at he
  exact he.symm

theorem finite_pole_subtraction (F : ℂ → Mat) (P : Finset ℂ) (Ω : Set ℂ)
    (R : P → ℂ → Mat)
    (hOff : ∀ z∈Ω,z∉P → AnalyticAt ℂ F z)
    (hRa : ∀ p,AnalyticAt ℂ (R p) 0)
    (hR : ∀ p : P,∀ᶠ s : ℂ in 𝓝[≠] 0,R p s=s • F (p.val+s)) :
    ∃ B : ℂ → Mat, AnalyticOnNhd ℂ B Ω ∧
      ∀ z, z∉P → B z = F z - ∑ p : P,(z-p.val)⁻¹ • R p 0 := by
  classical
  choose Q hQa hQ using (fun p : P => analytic_remove_local (hRa p) (hR p))
  let term := fun (p : P) (z : ℂ) => (z-p.val)⁻¹ • R p 0
  let B := fun z : ℂ => if h : z∈P then
    Q ⟨z,h⟩ z - ∑ p ∈ Finset.univ.erase (⟨z,h⟩ : P),term p z
    else F z-∑ p : P,term p z
  refine ⟨B,?_,fun z hz => dif_neg hz⟩
  have hanTerm (a : ℂ) (p : P) (hp : a≠p.val) : AnalyticAt ℂ (term p) a :=
    ((analyticAt_id.sub analyticAt_const).fun_inv (sub_ne_zero.mpr hp)).smul analyticAt_const
  intro a ha
  by_cases h : a∈P
  · let p : P := ⟨a,h⟩
    let L := fun z => Q p z - ∑ q ∈ Finset.univ.erase p,term q z
    have hl : AnalyticAt ℂ L a := by
      apply (hQa p).sub
      apply Finset.analyticAt_fun_sum
      intro q hq
      apply hanTerm
      exact fun he => (Finset.mem_erase.mp hq).1 (Subtype.ext he.symm)
    apply hl.congr
    have hOther : ∀ᶠ z : ℂ in 𝓝 a,∀ q : P, q≠p → z≠q.val := by
      apply Filter.eventually_all.mpr
      intro q
      by_cases he : q=p
      · exact Eventually.of_forall (fun _ hn => (hn he).elim)
      · filter_upwards [eventually_ne_nhds (show a≠q.val from fun eq => he (Subtype.ext eq.symm))]
          with z hz _
        exact hz
    have hq := eventually_nhdsWithin_iff.mp (hQ p)
    filter_upwards [hq,hOther] with z hqz hothers
    by_cases hz : z=a
    · subst z
      simp [B,L,p,h]
    have hzP : z∉P := fun hzP => by
      let q : P := ⟨z,hzP⟩
      exact (hothers q (fun he => hz (congrArg Subtype.val he))) rfl
    have he : Q p z = F z-term p z := hqz hz
    have hs := Finset.sum_erase_add (Finset.univ : Finset P) (fun q => term q z) (Finset.mem_univ p)
    rw [show B z = F z-∑ q : P,term q z from dif_neg hzP]
    change Q p z - (∑ q ∈ Finset.univ.erase p,term q z) = F z-∑ q : P,term q z
    rw [he,←hs]
    abel
  · let L := fun z => F z-∑ p : P,term p z
    have hl : AnalyticAt ℂ L a := (hOff a ha h).sub
      (Finset.analyticAt_fun_sum _ (fun p _ => hanTerm a p (fun he => h (he ▸ p.property))))
    apply hl.congr
    have hev : ∀ᶠ z : ℂ in 𝓝 a,∀ p : P, z≠p.val :=
      Filter.eventually_all.mpr (fun p => eventually_ne_nhds (fun he => h (he ▸ p.property)))
    filter_upwards [hev] with z hz
    have hzP : z∉P := fun he => hz ⟨z,he⟩ rfl
    simp [B,L,hzP]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I

theorem actual_memory_analytic_remainder (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcont : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (M M₁ M₂ γ γ₀ : ℝ)
    (hM : 0≤M) (hM₁ : 0≤M₁) (hM₂ : 0≤M₂) (hγ₀ : 0<γ₀) (hgap : γ₀<γ)
    (C₁ C₂ : ℝ → Matrix I I ℂ)
    (hC₁ : ∀ i j,ContinuousOn (fun t => C₁ t i j) (Ici 0))
    (hC₂ : ∀ i j,ContinuousOn (fun t => C₂ t i j) (Ioi 0))
    (dd : ∀ i j t,0<t → HasDerivAt (compressedEntry U J i j) (C₁ t i j) t)
    (dd₁ : ∀ i j t,0<t → HasDerivAt (fun s => C₁ s i j) (C₂ t i j) t)
    (dec : ∀ i j t,0<t → ‖compressedEntry U J i j t‖≤M*Real.exp (-γ*t))
    (dec₁ : ∀ i j t,0<t → ‖C₁ t i j‖≤M₁*Real.exp (-γ*t))
    (dec₂ : ∀ i j t,0<t → ‖C₂ t i j‖≤M₂*Real.exp (-γ*t))
    (D : Matrix I I ℂ) :
    ∃ (S : Finset ℂ) (η : ℝ) (R : S → ℂ → Matrix I I ℂ) (B : ℂ → Matrix I I ℂ),
      0<η ∧ η≤γ₀ ∧
      (∀ z,z∈S ↔ z.re=0 ∧ (actualG U J z).det=0) ∧
      (∀ p : S, (R p 0).PosSemidef ∧
        Set.range (R p 0).mulVec = {a | (actualG U J p.val).mulVec a=0}) ∧
      AnalyticOnNhd ℂ B {z | -η<z.re} ∧
      ∀ z, z∉S →
        B z = ((actualG U J z)⁻¹) - z • (1 : Matrix I I ℂ) + D -
          ∑ p : S, (z-p.val)⁻¹ • R p 0 := by
  obtain ⟨S,η,R,hη,hηγ,hmem,hstrip,hRes⟩ :=
    actual_memory_pole_catalogue U J hcont hc hu h0 M M₁ M₂ γ γ₀ hM hM₁ hM₂ hγ₀ hgap
      C₁ C₂ hC₁ hC₂ dd dd₁ dec dec₁ dec₂ D
  let F := fun z : ℂ => (actualG U J z)⁻¹-z • (1 : Matrix I I ℂ)+D
  have hoff (z : ℂ) (hz : z∈{z : ℂ | -η<z.re}) (hn : z∉S) : AnalyticAt ℂ F z := by
    change -η<z.re at hz
    have hdet : (actualG U J z).det≠0 := fun he => hn ((hstrip z hz.le).mp he)
    have hg (i j : I) : AnalyticAt ℂ (fun s => actualG U J s i j) z :=
      laplace_analytic_halfplane (compressedEntry U J i j) M γ
        (continuousOn_const.inner ((hcont (J (e j))).mono Ioi_subset_Ici_self))
        hM (dec i j) z (by change -γ<z.re; linarith)
    exact ((analytic_actual_inverse hg hdet).sub (analyticAt_id.smul analyticAt_const)).add
      analyticAt_const
  obtain ⟨B,hBa,hB⟩ := finite_pole_subtraction F S {z | -η<z.re} R hoff
    (fun p => (hRes p).1) (fun p => (hRes p).2.2.2.1)
  exact ⟨S,η,R,B,hη,hηγ,hmem,fun p => ⟨(hRes p).2.2.1,(hRes p).2.2.2.2⟩,hBa,hB⟩

#print axioms actual_memory_analytic_remainder

end MZResidue
