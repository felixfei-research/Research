import ASEPActualReferenceQ0QuadraticBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

abbrev ASEPReferenceEnd:=FiberPairLp→L[ℂ] FiberPairLp

def actualReferenceQ0Complement (n:ℕ):ASEPReferenceEnd:=
  ((16*(n:ℝ):ℝ):ℂ) • (1:ASEPReferenceEnd)-actualReferenceQ0Operator n

theorem actualReferenceQ0Complement_norm (n:ℕ):
    ‖actualReferenceQ0Complement n‖≤16*(n:ℝ):=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  simpa [actualReferenceQ0Complement] using actualReferenceQ0_complement_bound n f

def actualReferenceResolventOperator (n:ℕ) (lam a:ℝ):ASEPReferenceEnd:=
  (lam:ℂ) • (1:ASEPReferenceEnd)+(a:ℂ) • actualReferenceQ0Operator n

def actualReferenceResolventNeumann (n:ℕ) (lam a:ℝ):ASEPReferenceEnd:=
  ((a/(lam+a*(16*(n:ℝ))):ℝ):ℂ) • actualReferenceQ0Complement n

theorem actualReferenceResolventNeumann_norm (n:ℕ) (lam a:ℝ) (hlam:0<lam) (ha:0≤a):
    ‖actualReferenceResolventNeumann n lam a‖<1:=by
  have hden:0<lam+a*(16*(n:ℝ)):=by positivity
  rw [actualReferenceResolventNeumann,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (actualReferenceQ0Complement_norm n) (by positivity)).trans_lt
  rw [div_mul_eq_mul_div,div_lt_one hden]
  linarith

theorem actualReferenceResolventOperator_eq (n:ℕ) (lam a:ℝ) (hlam:0<lam) (ha:0≤a):
    actualReferenceResolventOperator n lam a=
      ((lam+a*(16*(n:ℝ)):ℝ):ℂ) • (1-actualReferenceResolventNeumann n lam a):=by
  have hden:0<lam+a*(16*(n:ℝ)):=by positivity
  have hd:((lam+a*(16*(n:ℝ)):ℝ):ℂ)≠0:=by exact_mod_cast hden.ne'
  let d:ℂ:=((lam+a*(16*(n:ℝ)):ℝ):ℂ)
  let r:ℂ:=((a/(lam+a*(16*(n:ℝ))):ℝ):ℂ)
  let M:ℂ:=((16*(n:ℝ):ℝ):ℂ)
  have he:d*r=(a:ℂ):=by
    unfold d r
    rw [Complex.ofReal_div,mul_div_cancel₀ _ hd]
  have hval:d-(a:ℂ)*M=(lam:ℂ):=by
    unfold d M
    push_cast
    ring
  change (lam:ℂ) • (1:ASEPReferenceEnd)+(a:ℂ) • actualReferenceQ0Operator n=
    d • ((1:ASEPReferenceEnd)-r • (M • (1:ASEPReferenceEnd)-actualReferenceQ0Operator n))
  rw [smul_sub,smul_smul,he,smul_sub,smul_smul,sub_sub_eq_add_sub,add_sub_assoc]
  rw [←hval,sub_smul]; abel

theorem actualReferenceResolventOperator_isUnit (n:ℕ) (lam a:ℝ) (hlam:0<lam) (ha:0≤a):
    IsUnit (actualReferenceResolventOperator n lam a):=by
  rw [actualReferenceResolventOperator_eq n lam a hlam ha]
  have hden:0<lam+a*(16*(n:ℝ)):=by positivity
  have hd:((lam+a*(16*(n:ℝ)):ℝ):ℂ)≠0:=by exact_mod_cast hden.ne'
  rw [Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr hd).map (algebraMap ℂ ASEPReferenceEnd)).mul
    (isUnit_one_sub_of_norm_lt_one (actualReferenceResolventNeumann_norm n lam a hlam ha))

#print axioms actualReferenceResolventOperator_isUnit
end
end ASEPTwoPin
