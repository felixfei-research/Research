import MZStripGlobal

open Matrix Set Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace MZResidue

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "E" => EuclideanSpace ℂ I

/-- Global finite imaginary pole set and a zero-free adjoining strip,
apart from those actual imaginary zeros. The true compressed semigroup
has only its original exponential decay and derivative inputs; high
frequency nonsingularity and finiteness are conclusions. -/
theorem actual_memory_finite_pole_strip (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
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
    (dec₂ : ∀ i j t,0<t → ‖C₂ t i j‖≤M₂*Real.exp (-γ*t)) :
    let S := {z : ℂ | z.re=0 ∧ (actualG U J z).det=0}
    S.Finite ∧ ∃ η,0<η ∧ η≤γ₀ ∧
      {z : ℂ | -η≤z.re ∧ (actualG U J z).det=0}=S := by
  let C : ℝ → Matrix I I ℂ := fun t => Matrix.of (fun i j => compressedEntry U J i j t)
  have hC0 : C 0=1 := by
    ext i j
    change inner ℂ (J (e i)) (U 0 (J (e j))) = _
    rw [h0,J.inner_map_map]
    rw [Matrix.one_apply]
    exact orthonormal_iff_ite.mp (EuclideanSpace.basisFun I ℂ).orthonormal i j
  have hC (i j : I) : ContinuousOn (fun t => C t i j) (Ici 0) :=
    continuousOn_const.inner (hcont (J (e j)))
  have hdiff : 0 < γ-γ₀ := sub_pos.mpr hgap
  have hA : 0≤ ‖C₁ 0‖ + M₂/(γ-γ₀) := by positivity
  obtain ⟨R,hRp,hfar⟩ := determinant_nonzero_far (actualG U J) γ₀
    (‖C₁ 0‖ + M₂/(γ-γ₀)) hA
    (fun z hz₀ hz => high_strip_matrix C C₁ C₂ hC0 M M₁ M₂ γ γ₀ hM hM₁ hM₂ hgap
      hC hC₁ hC₂ dd dd₁ dec dec₁ dec₂ z hz₀ hz)
  have hAOn : AnalyticOnNhd ℂ (fun z => (actualG U J z).det) {z | -γ<z.re} := by
    intro z hz
    apply analytic_det
    intro i j
    exact laplace_analytic_halfplane (compressedEntry U J i j) M γ
      ((hC i j).mono Ioi_subset_Ici_self) hM (dec i j) z hz
  have hRight (z : ℂ) (hz : 0<z.re) : (actualG U J z).det≠0 :=
    actualG_right_invertible U J hcont hc hu h0 z hz
  have hw : ∃ z : ℂ, -γ<z.re ∧ (actualG U J z).det≠0 :=
    ⟨1,by simp; linarith, hRight 1 (by simp)⟩
  exact strip_only_imaginary_zeros _ hγ₀
    (compact_strip_zeros_finite _ γ γ₀ R hgap hAOn hw hfar) hRight

/-- The resulting single finite catalogue carries the genuine local residue
at every entry, not arbitrary oscillation matrices. The strip assertion
rules out any additional poles there. -/
theorem actual_memory_pole_catalogue (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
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
    ∃ (S : Finset ℂ) (η : ℝ) (R : S → ℂ → Matrix I I ℂ),
      0<η ∧ η≤γ₀ ∧
      (∀ z, z∈S ↔ z.re=0 ∧ (actualG U J z).det=0) ∧
      (∀ z, -η≤z.re → ((actualG U J z).det=0 ↔ z∈S)) ∧
      ∀ p : S, AnalyticAt ℂ (R p) 0 ∧ R p 0 ≠ 0 ∧ (R p 0).PosSemidef ∧
        (∀ᶠ s : ℂ in 𝓝[≠] 0,
          R p s = s • (((actualG U J (p.val+s))⁻¹) - (p.val+s) • (1 : Matrix I I ℂ) + D)) ∧
        Set.range (R p 0).mulVec = {a | (actualG U J p.val).mulVec a=0} := by
  classical
  obtain ⟨hS,η,hη,hηγ,hstrip⟩ := actual_memory_finite_pole_strip U J hcont hc hu h0
    M M₁ M₂ γ γ₀ hM hM₁ hM₂ hγ₀ hgap C₁ C₂ hC₁ hC₂ dd dd₁ dec dec₁ dec₂
  let S := hS.toFinset
  have hmem : ∀ z, z∈S ↔ z.re=0 ∧ (actualG U J z).det=0 := fun z => by simp [S]
  have hpole (p : S) :
      ∃ R : ℂ → Matrix I I ℂ,
        AnalyticAt ℂ R 0 ∧ R 0 ≠ 0 ∧ (R 0).PosSemidef ∧
        (∀ᶠ s : ℂ in 𝓝[≠] 0,
          R s = s • (((actualG U J (p.val+s))⁻¹) - (p.val+s) • (1 : Matrix I I ℂ) + D)) ∧
        Set.range (R 0).mulVec = {a | (actualG U J p.val).mulVec a=0} := by
    have h := (hmem p.val).mp p.property
    have hp : ((p.val.im:ℝ):ℂ)*Complex.I = p.val := by
      apply Complex.ext
      · simp [Complex.mul_re,h.1]
      · simp [Complex.mul_im]
    simpa only [hp] using actual_memory_positive_residue U J hcont hc hu h0 M γ hM
      (by linarith) dec p.val.im (by simpa only [hp] using h.2) D
  choose R hR using hpole
  refine ⟨S,η,R,hη,hηγ,hmem,?_,hR⟩
  intro z hz
  rw [hmem]
  have h := Set.ext_iff.mp hstrip z
  simpa only [Set.mem_setOf_eq,hz,true_and] using h

#print axioms actual_memory_pole_catalogue
#print axioms actual_memory_finite_pole_strip
end MZResidue
