import FA1FLineTaylorPowers
import FA1FLineSemigroup
import Mathlib.Analysis.Normed.Group.Tannery
open Filter
open scoped BigOperators Topology
noncomputable section
namespace FA1FLine
open FA1FFront

lemma physicalSiteGenerator_norm (S : Finset ℤ) {q : ℝ} (hq : 0≤q) (hQ : q≤1) :
    ‖physicalSiteGenerator S q‖≤2*(S.card:ℝ) := by
  classical
  unfold physicalSiteGenerator
  refine (norm_sum_le S _).trans ?_
  have H (i : ℤ) (b : Bool) : ‖layoutPullback (refresh (i,b)) (refresh_continuous (i,b))-1‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans (by
      have E := layoutPullback_norm_le (refresh (i,b)) (refresh_continuous (i,b))
      have H1 : ‖(1:End LayoutObs)‖=1 := norm_one
      linarith only [E,H1])
  have J (i : ℤ) : ‖q • (layoutPullback (refresh (i,true)) (refresh_continuous (i,true))-1) +
      (1-q) • (layoutPullback (refresh (i,false)) (refresh_continuous (i,false))-1)‖≤2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hq,
      abs_of_nonneg (sub_nonneg.mpr hQ)]
    have B := add_le_add (mul_le_mul_of_nonneg_left (H i true) hq)
      (mul_le_mul_of_nonneg_left (H i false) (sub_nonneg.mpr hQ))
    exact B.trans_eq (by ring)
  exact (Finset.sum_le_sum (fun i _=>J i)).trans_eq (by simp [mul_comm])

lemma lineBox_card (N : ℕ) : (lineBox N).card=2*N+1 := by
  unfold lineBox
  rw [Int.card_Icc]
  omega

lemma physicalLineGen_norm (N : ℕ) {q : ℝ} (hq : 0≤q) (hQ : q≤1) :
    ‖physicalSiteGenerator (lineBox N) q‖≤4*(N:ℝ)+2 := by
  refine (physicalSiteGenerator_norm (lineBox N) hq hQ).trans_eq ?_
  rw [lineBox_card]
  push_cast
  ring

lemma allMarkStep_norm_le (N : ℕ) {q : ℝ} (hq : 0≤q) (hQ : q≤1) :
    ‖allMarkStep N q‖≤1 := by
  unfold allMarkStep
  refine (norm_sum_le (Finset.univ : Finset (FrontAction N))
    (fun a=>actionLaw N q a • markedPullback N (finiteMarkedAction a))).trans ?_
  have H (a : FrontAction N) :
      ‖actionLaw N q a • markedPullback N (finiteMarkedAction a)‖≤actionLaw N q a := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (actionLaw_nonneg N hq hQ a)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (markedPullback_norm_le N (finiteMarkedAction a)) (actionLaw_nonneg N hq hQ a)
  exact (Finset.sum_le_sum (fun a _=>H a)).trans_eq (actionLaw_sum N q)

lemma fullMarkedGen_norm (N : ℕ) {q : ℝ} (hq : 0≤q) (hQ : q≤1) :
    ‖fullMarkedGen N q‖≤2*(N+1:ℝ) := by
  rw [fullMarkedGen,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have H₁ : ‖(1:End (FiniteMarkedObs N))‖=1 := norm_one
  have E := (norm_sub_le (allMarkStep N q) (1:End (FiniteMarkedObs N))).trans <|
    add_le_add (allMarkStep_norm_le N hq hQ) H₁.le
  exact (mul_le_mul_of_nonneg_left E (by positivity : (0:ℝ)≤N+1)).trans_eq (by ring)

lemma linePower_norm_bound {q : ℝ} (hq : 0≤q) (hQ : q≤1) (m k : ℕ) (f : LayoutObs) :
    ‖linePower q m f k‖≤‖f‖*(4*(m+k:ℝ)+2)^k := by
  induction k with
  | zero => simp [linePower]
  | succ k ih =>
    change ‖physicalSiteGenerator (lineBox (m+k)) q (linePower q m f k)‖≤_
    have H := (physicalSiteGenerator (lineBox (m+k)) q).le_opNorm (linePower q m f k)
    have HN := physicalLineGen_norm (m+k) hq hQ
    rw [Nat.cast_add] at HN
    apply H.trans
    have A : 4*(m+k:ℝ)+2 ≤ 4*(m+k+1:ℝ)+2 := by linarith
    have B : 0≤4*(m+k:ℝ)+2 := by positivity
    refine (mul_le_mul HN ih (norm_nonneg _) B).trans ?_
    push_cast
    let X : ℝ := 4*(m+k:ℝ)+2
    let Y : ℝ := 4*(m+(k+1):ℝ)+2
    change X*(‖f‖*X^k) ≤ ‖f‖*Y^(k+1)
    rw [show X*(‖f‖*X^k)=‖f‖*X^(k+1) by rw [pow_succ]; ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold X; positivity)
      (by unfold X Y; linarith) _) (norm_nonneg f)

lemma evalExp_eq_tsum_scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : End E) (t : ℝ) (f : E) (u : E→L[ℝ] ℝ) :
    u (NormedSpace.exp ℝ (t • A) f)=
      ∑' k : ℕ, t^k/(k.factorial:ℝ) * u ((A^k) f) := by
  let ev := u.comp (ContinuousLinearMap.apply ℝ E f)
  change ev (NormedSpace.exp ℝ (t • A))=_
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=End E)),
    ev.map_tsum (NormedSpace.expSeries_summable' (𝕂:=ℝ) (t • A))]
  apply tsum_congr
  intro k
  have HP (k : ℕ) (g : E) : ((t • A)^k) g = t^k • (A^k) g := by
    induction k with
    | zero => simp
    | succ k IH =>
      rw [pow_succ',pow_succ' A,pow_succ' t,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
        IH,ContinuousLinearMap.smul_apply,map_smul,smul_smul]
  simp only [ev,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
    map_smul,smul_eq_mul,HP]
  ring

lemma expMajorant_term {C t D : ℝ} (hC : 0≤C) (ht : 0≤t) (hD : 0≤D)
    (k : ℕ) {v : ℝ} (hv : |v|≤C*(D+4*k)^k) :
    ‖t^k/(k.factorial:ℝ)*v‖≤ C*Real.exp D*(t*Real.exp 4)^k := by
  have HD : 0≤D+4*(k:ℝ) := by positivity
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_nonneg (pow_nonneg ht _),
    abs_of_nonneg (by positivity : (0:ℝ)≤k.factorial)]
  have H := Real.pow_div_factorial_le_exp _ HD k
  have HE : Real.exp (D+4*(k:ℝ))=Real.exp D*(Real.exp 4)^k := by
    rw [Real.exp_add,mul_comm (4:ℝ),Real.exp_nat_mul]
  rw [HE] at H
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
  calc
    _ = (C*t^k)*((D+4*(k:ℝ))^k/(k.factorial:ℝ)) := by ring
    _ ≤ (C*t^k)*(Real.exp D*(Real.exp 4)^k) := mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by rw [mul_pow]; ring

lemma expMajorant_summable {t C D : ℝ} (ht : 0≤t) (hsmall : t<Real.exp (-4)) :
    Summable (fun k : ℕ=>C*Real.exp D*(t*Real.exp 4)^k) := by
  have H : t*Real.exp 4<1 := by
    have E := mul_lt_mul_of_pos_right hsmall (Real.exp_pos 4)
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at E
    exact E
  exact (summable_geometric_of_lt_one (by positivity) H).mul_left _

#print axioms fullMarkedGen_norm
#print axioms linePower_norm_bound
end FA1FLine
