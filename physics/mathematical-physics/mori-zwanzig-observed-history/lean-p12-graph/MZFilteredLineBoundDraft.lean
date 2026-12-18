import MZFilteredComparisonDraft

open Matrix Set MeasureTheory
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1400000
noncomputable section
namespace MZResidue

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
local notation "E" => EuclideanSpace ℂ I
local notation "M" => Matrix I I ℂ

def lineConstant (a ρ : ℝ) : ℝ := 2*(1+|ρ-a|/ρ+1/ρ)^2

theorem norm_one_op : ‖(1:M)‖≤1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  change ‖(1:M).toEuclideanLin x‖ ≤ 1*‖x‖
  have h : (1:M).toEuclideanLin x=x := by
    apply WithLp.ofLp_injective
    rw [Matrix.ofLp_toEuclideanLin_apply,Matrix.one_mulVec]
  rw [h,one_mul]

theorem norm_scalar_shift (a ρ y : ℝ) :
    ‖(ρ:ℂ)-((a:ℂ)+(y:ℂ)*Complex.I)‖ ≤ |ρ-a|+|y| := by
  rw [show (ρ:ℂ)-((a:ℂ)+(y:ℂ)*Complex.I) = ((ρ-a:ℝ):ℂ) + (-y:ℝ)*Complex.I by push_cast; ring]
  refine (norm_add_le _ _).trans_eq ?_
  rw [Complex.norm_real,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_neg]

theorem filtered_pair_line_bound (G G' : M) (a ρ y ε : ℝ)
    (ha : 0<a) (hρ : 0<ρ) (hε : 0≤ε)
    (hG : G.det≠0) (hG' : G'.det≠0)
    (hh : ∀ v : E, ((a:ℂ)+(y:ℂ)*Complex.I).re*‖G.toEuclideanLin v‖^2 ≤ (probe v G).re)
    (hh' : ∀ v : E, ((a:ℂ)+(y:ℂ)*Complex.I).re*‖G'.toEuclideanLin v‖^2 ≤ (probe v G').re)
    (hd : ‖G'-G‖≤ε/a) :
    ‖filteredMatrix G' ((a:ℂ)+(y:ℂ)*Complex.I) ρ-filteredMatrix G ((a:ℂ)+(y:ℂ)*Complex.I) ρ‖
      ≤ min (2/ρ) (lineConstant a ρ*(ε/a)*(1+y^2)) := by
  let z : ℂ := (a:ℂ)+(y:ℂ)*Complex.I
  let R : M := filteredMatrix G z ρ
  let R' : M := filteredMatrix G' z ρ
  let D := 1+|ρ-a|/ρ+1/ρ
  have hD : 0≤D := by dsimp [D]; positivity
  have hR := filteredMatrix_norm_le G z ρ hρ hG hh
  have hR' := filteredMatrix_norm_le G' z ρ hρ hG' hh'
  have hfactor (A : M) (hA : ‖A‖≤1/ρ) : ‖(1:M)-((ρ:ℂ)-z) • A‖≤D*(1+|y|) := by
    calc
      _ ≤ ‖(1:M)‖+‖((ρ:ℂ)-z) • A‖ := norm_sub_le _ _
      _ ≤ 1+‖(ρ:ℂ)-z‖*‖A‖ := add_le_add norm_one_op (norm_smul_le _ _)
      _ ≤ 1+(|ρ-a|+|y|)*(1/ρ) := by
        have H := norm_scalar_shift a ρ y
        gcongr
      _ ≤ _ := by
        calc
          _ ≤ 1+(|ρ-a|+|y|)*(1/ρ) + (1/ρ+|y|+(|ρ-a|/ρ)*|y|) := by
            apply le_add_of_nonneg_right
            positivity
          _ = _ := by unfold D; ring
  have hsq : (D*(1+|y|))^2 ≤ lineConstant a ρ*(1+y^2) := by
    have hh : (1+|y|)^2≤2*(1+y^2) := by
      nlinarith [sq_abs y,sq_nonneg (|y|-1)]
    unfold lineConstant
    change _≤2*D^2*(1+y^2)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg D)).trans_eq (by ring)
  change ‖R'-R‖≤_
  apply le_min
  · exact (norm_sub_le _ _).trans ((add_le_add hR' hR).trans_eq (by ring))
  · rw [show R'-R = (1-((ρ:ℂ)-z) • R')*(G'-G)*(1-((ρ:ℂ)-z) • R) from
      filtered_difference_exact G G' z ρ hρ hG hG' hh hh']
    calc
      _ ≤ (‖(1:M)-((ρ:ℂ)-z) • R'‖*‖G'-G‖)*‖(1:M)-((ρ:ℂ)-z) • R‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (D*(1+|y|)*(ε/a))*(D*(1+|y|)) :=
        mul_le_mul (mul_le_mul (hfactor _ hR') hd (norm_nonneg _) (by positivity))
          (hfactor _ hR) (norm_nonneg _) (by positivity)
      _ = (D*(1+|y|))^2*(ε/a) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hsq (by positivity)).trans_eq (by ring)

theorem actual_filtered_line_bound
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (V : ℝ → H' →L[ℂ] H') (K : E →ₗᵢ[ℂ] H')
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hV : ∀ v, ContinuousOn (fun s => V s v) (Ici 0))
    (hUc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (hVc : ∀ s≥0,∀ v, ‖V s v‖≤‖v‖)
    (hUs : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (hVs : ∀ t≥0,∀ s≥0,∀ v,V t (V s v)=V (t+s) v)
    (hU0 : ∀ v,U 0 v=v) (hV0 : ∀ v,V 0 v=v)
    (ε a ρ y : ℝ) (hε : 0≤ε) (ha : 0<a) (hρ : 0<ρ)
    (hall : ∀ t≥0, ‖actualC V K t-actualC U J t‖≤ε) :
    let z : ℂ := (a:ℂ)+(y:ℂ)*Complex.I
    ‖filteredMatrix (actualG V K z) z ρ-filteredMatrix (actualG U J z) z ρ‖
      ≤ min (2/ρ) (lineConstant a ρ*(ε/a)*(1+y^2)) := by
  let z : ℂ := (a:ℂ)+(y:ℂ)*Complex.I
  have hzr : z.re=a := by simp [z,Complex.add_re,Complex.mul_re]
  have hz : 0<z.re := hzr.symm ▸ ha
  apply filtered_pair_line_bound _ _ a ρ y ε ha hρ hε
    (actualG_right_invertible U J hU hUc hUs hU0 z hz)
    (actualG_right_invertible V K hV hVc hVs hV0 z hz)
    (actualG_strong_real U J hU hUc hUs hU0 z hz)
    (actualG_strong_real V K hV hVc hVs hV0 z hz)
  simpa only [hzr] using actualG_comparison U J V K hU hV hUc hVc ε hε hall z hz

#print axioms actual_filtered_line_bound
end MZResidue
