import ChasmanHarmonicLowModes

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure MvPolynomial
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1800000

def plateAngularEigenvalue (d l:ℕ):ℝ:=(l:ℝ)*((l:ℝ)+(d:ℝ)-2)

def plateDegreeGroup {d:ℕ}(L:List (PlateHarmonicTerm d))(l:ℕ):PlatePoly d:=
  ((L.filter (fun t=>t.l=l)).map PlateHarmonicTerm.value).sum

lemma plate_degree_group_cons {d:ℕ}(t:PlateHarmonicTerm d)(L:List (PlateHarmonicTerm d))(l:ℕ):
    plateDegreeGroup (t::L) l=(if t.l=l then t.value else 0)+plateDegreeGroup L l:=by
  by_cases h:t.l=l <;> simp [plateDegreeGroup,h]

lemma plate_poly_rot_add {d:ℕ}(p q:PlatePoly d)(i j:Fin d):
    platePolyRot (p+q) i j=platePolyRot p i j+platePolyRot q i j:=by
  unfold platePolyRot;simp only [map_add,mul_add];ring

lemma plate_poly_rot_scalar {d:ℕ}(a:ℝ)(p:PlatePoly d)(i j:Fin d):
    platePolyRot (C a*p) i j=C a*platePolyRot p i j:=by
  unfold platePolyRot;simp only [pderiv_C_mul];ring

lemma plate_poly_casimir_add {d:ℕ}(p q:PlatePoly d):
    platePolyCasimir (p+q)=platePolyCasimir p+platePolyCasimir q:=by
  unfold platePolyCasimir
  simp_rw [plate_poly_rot_add,Finset.sum_add_distrib]

lemma plate_poly_casimir_scalar {d:ℕ}(a:ℝ)(p:PlatePoly d):
    platePolyCasimir (C a*p)=C a*platePolyCasimir p:=by
  unfold platePolyCasimir
  simp_rw [plate_poly_rot_scalar,←Finset.mul_sum]

lemma plate_poly_casimir_zero (d:ℕ):platePolyCasimir (0:PlatePoly d)=0:=by
  simp [platePolyCasimir,platePolyRot]

lemma plate_poly_casimir_sum {d:ℕ}{ι:Type*}(s:Finset ι)(p:ι→PlatePoly d):
    platePolyCasimir (∑j∈s,p j)=∑j∈s,platePolyCasimir (p j):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [plate_poly_casimir_zero]
  | insert a s ha IH=>rw [Finset.sum_insert ha,Finset.sum_insert ha,plate_poly_casimir_add,IH]

theorem plate_degree_group_eigen {d:ℕ}(L:List (PlateHarmonicTerm d))(l:ℕ):
    platePolyCasimir (plateDegreeGroup L l)= -C (2*plateAngularEigenvalue d l)*plateDegreeGroup L l:=by
  induction L with
  | nil=>simp [plateDegreeGroup,plate_poly_casimir_zero]
  | cons t L IH=>
    rw [plate_degree_group_cons,plate_poly_casimir_add,IH]
    by_cases h:t.l=l
    · rw [if_pos h,plate_harmonic_term_angular_eigen]
      unfold plateAngularEigenvalue
      rw [h];ring
    · rw [if_neg h,plate_poly_casimir_zero,zero_add,zero_add]

lemma plate_list_degree_bounded {d:ℕ}(L:List (PlateHarmonicTerm d)):
    ∃N:ℕ,∀t∈L,t.l<N:=by
  induction L with
  | nil=>exact ⟨0,by simp⟩
  | cons t L IH=>
    obtain ⟨N,hN⟩:=IH
    refine ⟨max (t.l+1) N,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
    · exact (hN u hu).trans_le (le_max_right _ _)

lemma plate_degree_groups_sum {d:ℕ}(L:List (PlateHarmonicTerm d))(N:ℕ)
    (hN:∀t∈L,t.l<N):
    (∑l∈Finset.range N,plateDegreeGroup L l)=plateHarmonicSum L:=by
  induction L with
  | nil=>simp [plateDegreeGroup,plateHarmonicSum]
  | cons t L IH =>
    simp_rw [plate_degree_group_cons,Finset.sum_add_distrib]
    rw [IH (fun u hu=>hN u (by simp [hu]))]
    have hlt:t.l∈Finset.range N:=Finset.mem_range.mpr (hN t (by simp))
    simp [Finset.sum_ite_eq,hlt,plateHarmonicSum]

lemma plate_angular_eigenvalue_strict {d l m:ℕ}(hd:2≤d)(h:l<m):
    plateAngularEigenvalue d l<plateAngularEigenvalue d m:=by
  unfold plateAngularEigenvalue
  have hD:(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hL:(l:ℝ)<m:=by exact_mod_cast h
  have hM:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have h0:0≤(l:ℝ):=by positivity
  have H:=mul_pos (sub_pos.mpr hL) (show 0<(m:ℝ)+(l:ℝ)+(d:ℝ)-2 by linarith)
  nlinarith only [H]

lemma plate_angular_high_eigenvalue {d l:ℕ}(hd:2≤d)(hl:2≤l):
    2*(d:ℝ)≤plateAngularEigenvalue d l:=by
  unfold plateAngularEigenvalue
  have hD:(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hL:(2:ℝ)≤(l:ℝ):=by exact_mod_cast hl
  have H:=mul_nonneg (show 0<=(l:ℝ)-2 by linarith) (show 0<=(l:ℝ)+(d:ℝ) by positivity)
  nlinarith only [H]

def plateProbePolyPair {d:ℕ}(n:ℕ)(p q:PlatePoly d):ℝ:=
  plateProbePair n (plateAngularProbe n p) q

lemma plate_probe_poly_pair_symm {d:ℕ}(n:ℕ)(p q:PlatePoly d):
    plateProbePolyPair n p q=plateProbePolyPair n q p:=plate_ball_pair_comm _ _

lemma plate_probe_poly_pair_self {d:ℕ}(n:ℕ)(p:PlatePoly d):
    plateProbePolyPair n p p=∫x in actualOriginBall d,(plateAngularProbe n p x)^2:=by
  unfold plateProbePolyPair plateProbePair plateBallPair;simp only [pow_two]

lemma plate_probe_poly_pair_self_nonneg {d:ℕ}(n:ℕ)(p:PlatePoly d):
    0≤plateProbePolyPair n p p:=by rw [plate_probe_poly_pair_self];exact integral_nonneg (fun _=>sq_nonneg _)

lemma plate_probe_poly_pair_sum_right {d:ℕ}{ι:Type*}(n:ℕ)(p:PlatePoly d)(s:Finset ι)(q:ι→PlatePoly d):
    plateProbePolyPair n p (∑i∈s,q i)=∑i∈s,plateProbePolyPair n p (q i):=
  plate_probe_pair_sum n (plate_probe_ball_memLp n p) s q

lemma plate_probe_poly_pair_scalar_right {d:ℕ}(n:ℕ)(p q:PlatePoly d)(a:ℝ):
    plateProbePolyPair n p (C a*q)=a*plateProbePolyPair n p q:=plate_probe_pair_scalar n _ a q

/-- Different exact homogeneous harmonic angular degrees are orthogonal
on the physical cutoff ball, by symmetry of the actual weak form. -/
theorem plate_degree_group_orthogonal {d:ℕ}(hd:2≤d)(n:ℕ)(L:List (PlateHarmonicTerm d))(l m:ℕ)(hne:l≠m):
    plateProbePolyPair n (plateDegreeGroup L l) (plateDegreeGroup L m)=0:=by
  let p:=plateDegreeGroup L l
  let q:=plateDegreeGroup L m
  have E₁:=plate_probe_angular_pair_eigen hd n p q (plateAngularEigenvalue d m) (plate_degree_group_eigen L m)
  have E₂:=plate_probe_angular_pair_eigen hd n q p (plateAngularEigenvalue d l) (plate_degree_group_eigen L l)
  have S:=plate_probe_angular_pair_symm n p q
  change _=plateAngularEigenvalue d m*plateProbePolyPair n p q at E₁
  change _=plateAngularEigenvalue d l*plateProbePolyPair n q p at E₂
  rw [plate_probe_poly_pair_symm n q p] at E₂
  rw [E₁,E₂] at S
  have H:plateAngularEigenvalue d m≠plateAngularEigenvalue d l:=by
    rcases lt_or_gt_of_ne hne with h|h
    · exact (plate_angular_eigenvalue_strict hd h).ne'
    · exact (plate_angular_eigenvalue_strict hd h).ne
  have P:(plateAngularEigenvalue d m-plateAngularEigenvalue d l)*plateProbePolyPair n p q=0:=by
    rw [sub_mul,S];ring
  exact (mul_eq_zero.mp P).resolve_left (sub_ne_zero.mpr H)

lemma plate_probe_poly_pair_weighted_sum {d:ℕ}{ι:Type*}[DecidableEq ι](n:ℕ)
    (s:Finset ι)(p:ι→PlatePoly d)(a b:ι→ℝ)
    (hOrth:∀i∈s,∀j∈s,i≠j→plateProbePolyPair n (p i) (p j)=0):
    plateProbePolyPair n (∑i∈s,C (a i)*p i) (∑i∈s,C (b i)*p i)=
      ∑i∈s,a i*b i*plateProbePolyPair n (p i) (p i):=by
  rw [plate_probe_poly_pair_symm,plate_probe_poly_pair_sum_right]
  apply Finset.sum_congr rfl
  intro i hi
  rw [plate_probe_poly_pair_scalar_right,plate_probe_poly_pair_symm,plate_probe_poly_pair_sum_right]
  have E:(∑j∈s,plateProbePolyPair n (p i) (C (b j)*p j))=b i*plateProbePolyPair n (p i) (p i):=by
    simp_rw [plate_probe_poly_pair_scalar_right]
    exact Finset.sum_eq_single i (fun j hj hji=>by rw [hOrth i hi j hj (Ne.symm hji),mul_zero])
      (fun hn=>False.elim (hn hi))
  rw [E];ring

lemma plate_first_degree_group_low_zero {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (T:PlateBallNormalizedTrial d)(hMin:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ)
    (hF:Measurable T.F)(hG:∀j,Measurable (T.G j))(hH:∀j k,Measurable (T.H j k))
    (hP:(∫x in actualOriginBall d,(plateHaarAvgF (plateTraceWeight d) T.F x)^2)=0)
    (n:ℕ)(L:List (PlateHarmonicTerm d))(l:ℕ)(hlo:l<2):
    plateProbePair n T.F (plateDegreeGroup L l)=0:=by
  induction L with
  | nil=>simp [plateDegreeGroup,plate_probe_pair_zero]
  | cons t L IH=>
    rw [plate_degree_group_cons,plate_probe_pair_add n T.weak.1,IH,add_zero]
    by_cases h:t.l=l
    · rw [if_pos h]
      exact plate_first_harmonic_low_pair_zero hd hτ hσ hσ' T hMin hF hG hH hP n t (h.symm ▸ hlo)
    · rw [if_neg h,plate_probe_pair_zero]

#print axioms plate_degree_group_eigen
#print axioms plate_degree_group_orthogonal
#print axioms plate_probe_poly_pair_weighted_sum
end
end ChasmanFreePlate
