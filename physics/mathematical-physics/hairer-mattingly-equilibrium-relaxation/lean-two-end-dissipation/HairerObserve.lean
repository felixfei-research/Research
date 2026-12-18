import HairerBreather
import HairerBreatherParam
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open Set Filter MeasureTheory
open scoped Topology Interval BigOperators
namespace HairerObserve

def depth (N i : ℕ) : ℕ := min i (N-i)
def pathDeg (N i : ℕ) : ℝ := if i=0 ∨ i=N then 1 else 2

theorem depth_le_half {N i : ℕ} : depth N i            ≤            N/2 := by
  unfold depth
  omega

theorem neighboring_depth_left {N i : ℕ} (hi : 0 < i) (hN : i           ≤           N) :
    depth N (i-1)            ≤            1+depth N i ∧ depth N i            ≤            1+depth N (i-1) := by
  unfold depth
  omega

theorem neighboring_depth_right {N i : ℕ} (hN : i<N) :
    depth N (i+1)            ≤            1+depth N i ∧ depth N i            ≤            1+depth N (i+1) := by
  unfold depth
  omega

theorem left_depth_outside {N i : ℕ} (hi : 0 < i) (hN : 2*i           ≤           N) :
    depth N (i-1)+1 = depth N i := by
  unfold depth
  omega

theorem right_depth_outside {N i : ℕ} (hi : i<N) (hN : N           ≤           2*i) :
    depth N (i+1)+1 = depth N i := by
  unfold depth
  omega

theorem right_depth_inward {N i : ℕ} (hi : 2*(i+1)           ≤           N) :
    depth N (i+1) = 1+depth N i := by
  unfold depth
  omega

theorem left_depth_inward {N i : ℕ} (hi : 0 < i) (hN : N           ≤           2*(i-1)) (hiN : i           ≤           N) :
    depth N (i-1) = 1+depth N i := by
  unfold depth
  omega

theorem rescale_neighbor (ε y : ℝ) {a b : ℕ} (h : b           ≤           1+a) :
    ε^a*(ε*y)=ε^(1+a-b)*(ε^b*y) := by
  rw [mul_left_comm (ε^a),←mul_assoc,←pow_succ',←mul_assoc,←pow_add]
  rw [Nat.sub_add_cancel h]
  rw [Nat.add_comm a 1]

theorem rescale_dissipation_coordinates (N : ℕ) (ε : ℝ) (he : 0 < ε) (he1 : ε           ≤           1)
    (y yp : Fin (N+1)→ℝ) :
    ε^(2*(N/2))*(∑ i : Fin (N+1),((y i)^2+(yp i)^2))            ≤           
      ∑ i : Fin (N+1),((ε^(depth N i)*(y i))^2+(ε^(depth N i)*(yp i))^2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hP : ε^(2*(N/2))           ≤           ε^(2*(depth N i)) :=
    pow_le_pow_of_le_one he.le he1 (Nat.mul_le_mul_left 2 depth_le_half)
  have hn : 0           ≤           y i ^ 2 + yp i ^ 2 := by positivity
  have hh := mul_le_mul_of_nonneg_right hP hn
  have hp : ε^(2*(depth N i))=(ε^(depth N i))^2 := by rw [Nat.mul_comm,pow_mul]
  rw [hp] at hh; nlinarith only [hh]


abbrev Time := Icc (0:ℝ) 1

theorem normalized_flow_has_compact_subsequence {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [ProperSpace H]
    (f df : ℕ→ℝ→H) (A : ℝ) (hA : 0          ≤          A)
    (hinit : ∀ n, ‖f n 0‖           ≤           1)
    (hderiv : ∀ n t, t∈Icc (0:ℝ) 1 → HasDerivAt (f n) (df n t) t)
    (hbound : ∀ n t, t∈Icc (0:ℝ) 1 → ‖df n t‖           ≤           A*‖f n t‖) :
    let B : ℕ → BoundedContinuousFunction Time H := fun n =>
       BoundedContinuousFunction.mkOfCompact
         ⟨fun t => f n t, continuousOn_iff_continuous_restrict.mp
           (fun t ht => (hderiv n t ht).continuousAt.continuousWithinAt)⟩
    ∃ u : BoundedContinuousFunction Time H, ∃ φ : ℕ→ℕ, StrictMono φ ∧
       Tendsto (B ∘ φ) atTop (𝓝 u) := by
  intro B
  have hG (n : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖f n t‖           ≤           Real.exp A := by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (fun t ht => (hderiv n t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv n t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt)
      (hinit n) (fun t ht => (hbound n t ⟨ht.1,ht.2.le⟩).trans_eq (add_zero _).symm) t ht
    rw [gronwallBound_ε0,one_mul,sub_zero] at h
    exact h.trans (Real.exp_le_exp.mpr (by nlinarith [ht.2]))
  have hLip n (x y : Time) : dist (B n x) (B n y)           ≤           (A*Real.exp A)*dist x y := by
    change dist (f n x) (f n y)           ≤           _
    rw [dist_eq_norm,Subtype.dist_eq,dist_eq_norm]
    apply (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hderiv n t ht).differentiableAt) ?_ y.property x.property
    intro t ht
    rw [(hderiv n t ht).deriv]
    exact (hbound n t ht).trans (mul_le_mul_of_nonneg_left (hG n t ht) hA)
  have hEq : Equicontinuous ((↑) : (range B) → Time → H) := by
    apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    have hc : 0 < A*Real.exp A+1 := by positivity
    refine ⟨ε/(A*Real.exp A+1),div_pos hε hc,?_⟩
    rintro x y hxy ⟨b,⟨n,rfl⟩⟩
    exact (hLip n x y).trans_lt
      ((mul_le_mul_of_nonneg_right (by linarith : A*Real.exp A           ≤           A*Real.exp A+1) dist_nonneg).trans_lt
        (by linarith only [(lt_div_iff₀ hc).mp hxy]))
  have hAA := BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0:H) (Real.exp A)) (isCompact_closedBall _ _) (range B)
    (by rintro _ x ⟨n,rfl⟩; exact Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hG n x x.property))
    hEq
  obtain ⟨u,_,φ,hφ,hu⟩ := hAA.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨u,φ,hφ,hu⟩


open HairerBreather
local notation "P" => Phase (1:ℝ)
def zTime : Time := ⟨0,by norm_num⟩
def eTime : Time := ⟨1,by norm_num⟩
local notation "J" => primCLM (T:=(1:ℝ)) (by norm_num)

theorem derivative_integrates_on_phase (f : ℝ→ℝ) (h : P)
    (hd : ∀ t : Time, HasDerivAt f (h t) t.val)
    (hf : Continuous f) :
    (⟨fun t : Time => f t.val, hf.comp continuous_subtype_val⟩ : P) =
       J h + ContinuousMap.const Time (f 0) := by
  ext x
  have hA : ∀ t ∈ uIcc 0 x.val, HasDerivAt f (extend (T:=(1:ℝ)) (by norm_num) h t) t := by
    intro t ht
    rw [uIcc_of_le x.prop.1] at ht
    let y : Time := ⟨t,ht.1,ht.2.trans x.prop.2⟩
    exact (extend_on_phase (by norm_num) h y).symm ▸ hd y
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt hA
    ((extend_cont (by norm_num) h).intervalIntegrable _ _)
  change f x.val = (∫ t in 0..x.val, extend (by norm_num) h t) + f 0
  linarith

theorem phase_primitive_injective : Function.Injective (J : P→L[ℝ] P) := by
  intro f g h
  apply ContinuousMap.ext
  intro x
  have hh : prim (T:=(1:ℝ)) (by norm_num) f =ᶠ[𝓝[Time] x.val]
      prim (by norm_num) g :=
    (show ∀ᶠ t in 𝓝[Time] x.val, t∈Time from self_mem_nhdsWithin).mono
      fun t ht => congrArg (fun z : P => z ⟨t,ht⟩) h
  have hdf := (prim_deriv (by norm_num) f x.val).hasDerivWithinAt (s:=Time)
  have hdg := (prim_deriv (by norm_num) g x.val).hasDerivWithinAt (s:=Time)
  have heq := (hdf.congr_of_eventuallyEq hh.symm ((congrArg (fun z : P => z x) h).symm)).derivWithin
    (uniqueDiffOn_Icc_zero_one x.val x.prop)
  rw [hdg.derivWithin (uniqueDiffOn_Icc_zero_one x.val x.prop)] at heq
  simpa [extend_on_phase] using heq.symm

theorem phase_square_integral_zero (f : P) (h : (J (f*f)) eTime=0) : f=0 := by
  have nn t : 0           ≤           extend (T:=(1:ℝ)) (by norm_num) (f*f) t := by
    change 0           ≤           f (Set.projIcc 0 1 (by norm_num) t) * f (Set.projIcc 0 1 (by norm_num) t)
    exact mul_self_nonneg _
  have hprim : J (f*f) = 0 := by
    ext x
    change (∫ t in 0..x.val, extend (T:=(1:ℝ)) (by norm_num) (f*f) t) = 0
    have a := intervalIntegral.integral_nonneg (μ:=volume) (a:=0) (b:=x.val) x.prop.1 (fun t _ => nn t)
    have b := intervalIntegral.integral_nonneg (μ:=volume) (a:=x.val) (b:=1) x.prop.2 (fun t _ => nn t)
    have hi := (extend_cont (T:=(1:ℝ)) (by norm_num) (f*f)).intervalIntegrable (μ:=volume)
    have ab := intervalIntegral.integral_add_adjacent_intervals (hi 0 x.val) (hi x.val 1)
    change (∫ t in (0:ℝ)..1, extend (T:=(1:ℝ)) (by norm_num) (f*f) t)=0 at h
    linarith
  have hsq : f*f=0 := phase_primitive_injective (by simpa using hprim)
  ext x
  have hz := congrArg (fun q : P => q x) hsq
  change f x*f x=0 at hz
  exact mul_self_eq_zero.mp hz


abbrev Site (N : ℕ) := Fin (N+1)
abbrev State (N : ℕ) := (Site N→ℝ) × (Site N→ℝ)
def firstSite (N : ℕ) : Site N := ⟨0,by omega⟩
def lastSite (N : ℕ) : Site N := ⟨N,by omega⟩
def leftSite {N : ℕ} (i : Site N) : Site N := ⟨i.val-1,by omega⟩
def rightSite {N : ℕ} (i : Site N) : Site N :=
  if h : i.val < N then ⟨i.val+1,by omega⟩ else i
def lCoeff {N : ℕ} (ε : ℝ) (i : Site N) : ℝ :=
  if i.val=0 then 0 else ε^(1+depth N i-depth N (leftSite i))
def rCoeff {N : ℕ} (ε : ℝ) (i : Site N) : ℝ :=
  if i.val=N then 0 else ε^(1+depth N i-depth N (rightSite i))

theorem lCoeff_later {N : ℕ} (ε : ℝ) (i : Site N) (h : 2*i.val          ≤          N) :
    lCoeff ε i = if i.val=0 then 0 else ε^2 := by
  unfold lCoeff
  split
  · rfl
  · rw [leftSite]
    congr 1
    change 1+depth N i.val-depth N (i.val-1)=2
    have hD := left_depth_outside (i:=i.val) (by omega) h
    omega

theorem rCoeff_earlier {N : ℕ} (ε : ℝ) (i : Site N) (h : N          ≤          2*i.val) :
    rCoeff ε i = if i.val=N then 0 else ε^2 := by
  unfold rCoeff
  split
  · rfl
  · have hi : i.val < N := by omega
    rw [rightSite,dif_pos hi]
    congr 1
    change 1+depth N i.val-depth N (i.val+1)=2
    have hD := right_depth_outside hi h
    omega

theorem rCoeff_one {N : ℕ} (ε : ℝ) (i : Site N) (h : 2*(i.val+1)          ≤          N) :
    rCoeff ε i = 1 := by
  have hi : i.val < N := by omega
  rw [rCoeff,if_neg hi.ne,rightSite,dif_pos hi]
  change ε^(1+depth N i.val-depth N (i.val+1))=_
  rw [right_depth_inward (i:=i.val) h,Nat.sub_self,pow_zero]

theorem lCoeff_one {N : ℕ} (ε : ℝ) (i : Site N) (h : N          ≤          2*(i.val-1)) (hp : 0 < i.val) :
    lCoeff ε i = 1 := by
  rw [lCoeff,if_neg hp.ne',leftSite]
  change ε^(1+depth N i.val-depth N (i.val-1))=_
  rw [left_depth_inward hp h (by omega),Nat.sub_self,pow_zero]

theorem lCoeff_abs_bound {N : ℕ} {ε : ℝ} (he : 0          ≤          ε) (hε : ε          ≤          1) (i : Site N) :
    |lCoeff ε i|          ≤          1 := by
  unfold lCoeff
  split
  · simp
  · rw [abs_of_nonneg (pow_nonneg he _)]
    exact pow_le_one₀ he hε

theorem rCoeff_abs_bound {N : ℕ} {ε : ℝ} (he : 0          ≤          ε) (hε : ε          ≤          1) (i : Site N) :
    |rCoeff ε i|          ≤          1 := by
  unfold rCoeff
  split
  · simp
  · rw [abs_of_nonneg (pow_nonneg he _)]
    exact pow_le_one₀ he hε

noncomputable def component {N : ℕ} (i : Site N) (b : Bool) :
    State N →L[ℝ] ℝ :=
  let F := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Site N => ℝ) i
  if b then F.comp (ContinuousLinearMap.snd ℝ _ _) else F.comp (ContinuousLinearMap.fst ℝ _ _)

@[simp] theorem component_false {N : ℕ} (i : Site N) (u : State N) :
    component i false u = u.1 i := rfl
@[simp] theorem component_true {N : ℕ} (i : Site N) (u : State N) :
    component i true u = u.2 i := rfl
theorem component_norm_le {N : ℕ} (i : Site N) (b : Bool) (u : State N) :
    ‖component i b u‖          ≤          ‖u‖ := by
  rw [Prod.norm_def]
  cases b
  · exact (norm_le_pi_norm u.1 i).trans (le_max_left _ _)
  · exact (norm_le_pi_norm u.2 i).trans (le_max_right _ _)

noncomputable def phaseComponent {N : ℕ} (i : Site N) (b : Bool)
    (u : BoundedContinuousFunction Time (State N)) : P :=
  ⟨fun t => component i b (u t), (component i b).continuous.comp u.continuous⟩

theorem phaseComponent_continuous {N : ℕ} (i : Site N) (b : Bool) :
    Continuous (phaseComponent i b) := by
  apply (LipschitzWith.of_dist_le_mul (K:=1) fun u v => ?_).continuous
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  change ‖component i b (u t)-component i b (v t)‖          ≤          ‖u-v‖
  rw [←map_sub]
  exact (component_norm_le i b ((u-v) t)).trans (BoundedContinuousFunction.norm_coe_le_norm _ _)


local notation "Cst" => ContinuousMap.const Time

theorem limit_derivative_zero_if_value_zero {z w : ℕ→P} {Z W : P}
    (hz : Tendsto z atTop (𝓝 Z)) (hw : Tendsto w atTop (𝓝 W))
    (hODE : ∀ n, z n = J (w n) + Cst (z n zTime))
    (hZ : Z=0) : W=0 := by
  have heval : Continuous (fun x : P => x zTime) := continuous_eval_const _
  have hC : Continuous (fun x : ℝ => (Cst x : P)) := ContinuousMap.continuous_const'
  have hlim : Tendsto (fun n => J (w n)+Cst (z n zTime)) atTop
      (𝓝 (J W+Cst (Z zTime))) :=
    (((J : P→L[ℝ] P).continuous.continuousAt.tendsto.comp hw).add
      (hC.continuousAt.tendsto.comp (heval.continuousAt.tendsto.comp hz)))
  have hEq := tendsto_nhds_unique hz (hlim.congr fun n => (hODE n).symm)
  apply phase_primitive_injective
  simpa [hZ] using hEq.symm

theorem limit_neighbor_zero {w a z d v other : ℕ→P} {V O : P} (ε : ℕ→ℝ) (A D : ℝ)
    (hw : Tendsto w atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 V)) (ho : Tendsto other atTop (𝓝 O))
    (he : Tendsto ε atTop (𝓝 0))
    (ha : ∀ n, ‖a n‖         ≤         A) (hd : ∀ n, ‖d n‖         ≤         D)
    (eσ : ℕ→ℝ) (hs : ∀ n, |eσ n|         ≤         (ε n)^2)
    (hODE : ∀ n, w n = J (-(a n*z n)+eσ n • other n+v n-d n*w n) + Cst (w n zTime)) : V=0 := by
  have hm {a z : ℕ→P} {A : ℝ} (ha : ∀ n, ‖a n‖         ≤         A) (hz : Tendsto z atTop (𝓝 0)) :
      Tendsto (fun n => a n*z n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n =>
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (ha n) (norm_nonneg _)))
    simpa using hz.norm.const_mul A
  have hl : Tendsto eσ atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hs n)
    simpa using he.pow 2
  have hlim0 : Tendsto (fun n => -(a n*z n)+eσ n • other n+v n-d n*w n) atTop (𝓝 V) := by
    simpa using ((((hm ha hz).neg.add (hl.smul ho)).add hv).sub (hm hd hw))
  have heval : Continuous (fun x : P => x zTime) := continuous_eval_const _
  have hC : Continuous (fun x : ℝ => (Cst x : P)) := ContinuousMap.continuous_const'
  have hlim := ((J : P→L[ℝ] P).continuous.continuousAt.tendsto.comp hlim0).add
      (hC.continuousAt.tendsto.comp (heval.continuousAt.tendsto.comp hw))
  have hlim' : Tendsto w atTop (𝓝 (J V)) := by
    simpa using hlim.congr fun n => (hODE n).symm
  apply phase_primitive_injective
  simpa using tendsto_nhds_unique hlim' hw

theorem phase_all_zero_of_inward_propagation {N : ℕ} (z : Site N→P)
    (h0 : z (firstSite N)=0) (hN : z (lastSite N)=0)
    (hR : ∀ i : Site N, 2*(i.val+1)          ≤          N → z i=0 → z (rightSite i)=0)
    (hL : ∀ i : Site N, 0 < i.val → N          ≤          2*(i.val-1) → z i=0 → z (leftSite i)=0) :
    ∀ i, z i=0 := by
  have leftAll (n : ℕ) : ∀ i : Site N, i.val=n → 2*n          ≤          N → z i=0 := by
    induction n with
    | zero =>
      intro i hi _
      have : i=firstSite N := Fin.ext hi
      exact this ▸ h0
    | succ n ih =>
      intro i hi hN'
      let a : Site N := ⟨n,by omega⟩
      have hA : a.val < N := by dsimp [a]; omega
      have hEq : rightSite a=i := by
        apply Fin.ext
        simp [rightSite,dif_pos hA,a,hi]
      exact hEq ▸ hR a hN' (ih a rfl (by omega))
  have rightAll (n : ℕ) : ∀ i : Site N, N-i.val=n → N          ≤          2*i.val → z i=0 := by
    induction n with
    | zero =>
      intro i hi _
      have : i=lastSite N := Fin.ext (by dsimp [lastSite]; omega)
      exact this ▸ hN
    | succ n ih =>
      intro i hi hN'
      let a : Site N := ⟨i.val+1,by omega⟩
      have hEq : leftSite a=i := by
        apply Fin.ext
        simp [leftSite,a]
      have hh := ih a (by dsimp [a]; omega) (by dsimp [a]; omega)
      exact hEq ▸ hL a (by dsimp [a]; omega) (by dsimp [a]; omega) hh
  intro i
  by_cases b : 2*i.val          ≤          N
  · exact leftAll i.val i rfl b
  · exact rightAll (N-i.val) i rfl (by omega)


noncomputable def chainRhs {N : ℕ} (ε : ℝ) (a d : Site N→ℝ) (x : State N) : State N :=
  (x.2, fun i => -(a i*x.1 i)+lCoeff ε i*x.1 (leftSite i)+rCoeff ε i*x.1 (rightSite i)-d i*x.2 i)

theorem chainRhs_bound {N : ℕ} {ε A D : ℝ} (he : 0         ≤         ε) (hε : ε         ≤         1)
    (hA : 0         ≤         A) (hD : 0         ≤         D) (a d : Site N→ℝ)
    (ha : ∀ i, |a i|         ≤         A) (hd : ∀ i, |d i|         ≤         D) (x : State N) :
    ‖chainRhs ε a d x‖         ≤         (A+D+3)*‖x‖ := by
  have hM : 0         ≤         ‖x‖ := norm_nonneg _
  have M0 (i : Site N) : ‖x.1 i‖         ≤         ‖x‖ := component_norm_le i false x
  have M1 (i : Site N) : ‖x.2 i‖         ≤         ‖x‖ := component_norm_le i true x
  rw [Prod.norm_def,max_le_iff]
  refine ⟨(le_max_right ‖x.1‖ _).trans ?_,?_⟩
  · change ‖x‖         ≤         (A+D+3)*‖x‖
    nlinarith only [mul_nonneg hM hA,mul_nonneg hM hD,hM]
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    change |-(a i*x.1 i)+lCoeff ε i*x.1 (leftSite i)+rCoeff ε i*x.1 (rightSite i)-d i*x.2 i|         ≤         _
    have hb := abs_sub (-(a i*x.1 i)+lCoeff ε i*x.1 (leftSite i)+rCoeff ε i*x.1 (rightSite i)) (d i*x.2 i)
    have hl := abs_add_le (-(a i*x.1 i)+lCoeff ε i*x.1 (leftSite i)) (rCoeff ε i*x.1 (rightSite i))
    have hm := abs_add_le (-(a i*x.1 i)) (lCoeff ε i*x.1 (leftSite i))
    simp only [abs_neg,abs_mul] at hb hl hm
    simp only [Real.norm_eq_abs] at M0 M1
    have h1 := mul_le_mul (ha i) (M0 i) (abs_nonneg _) hA
    have h2 := mul_le_mul (lCoeff_abs_bound he hε i) (M0 (leftSite i)) (abs_nonneg _) zero_le_one
    have h3 := mul_le_mul (rCoeff_abs_bound he hε i) (M0 (rightSite i)) (abs_nonneg _) zero_le_one
    have h4 := mul_le_mul (hd i) (M1 i) (abs_nonneg _) hD
    nlinarith only [hb,hl,hm,h1,h2,h3,h4,hM]

noncomputable def phaseOf (f : ℝ→ℝ) (hf : Continuous f) : P :=
  ⟨fun t => f t.val, hf.comp continuous_subtype_val⟩

theorem phaseOf_norm_bound (f : ℝ→ℝ) (hf : Continuous f) (C : ℝ) (hC : 0        ≤        C)
    (h : ∀ t∈Icc (0:ℝ) 1, |f t|        ≤        C) : ‖phaseOf f hf‖        ≤        C :=
  (ContinuousMap.norm_le _ hC).2 fun ⟨t,ht⟩ => by simpa [phaseOf,Real.norm_eq_abs] using h t ht

noncomputable def EndWindow {N : ℕ} (u : ℝ→State N) : ℝ :=
  ∫ t in (0:ℝ)..1, (u t).1 (firstSite N)^2+(u t).1 (lastSite N)^2

theorem endpoint_window_nonneg {N : ℕ} (u : ℝ→State N) : 0        ≤        EndWindow u :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ => by positivity

theorem phase_measure_agrees {N : ℕ} (u : ℝ→State N)
    (b : BoundedContinuousFunction Time (State N)) (h : ∀ t : Time, b t=u t.val) :
    EndWindow u =
      (J ((phaseComponent (firstSite N) false b)^2)) eTime+
      (J ((phaseComponent (lastSite N) false b)^2)) eTime := by
  rw [←ContinuousMap.add_apply,←map_add]
  change (∫ t in (0:ℝ)..1, _) = ∫ t in (0:ℝ)..1, _
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (0:ℝ)        ≤        1)] at ht
  let x : Time := ⟨t,ht⟩
  let F : P := (phaseComponent (firstSite N) false b)^2+(phaseComponent (lastSite N) false b)^2
  change (u t).1 (firstSite N)^2+(u t).1 (lastSite N)^2 = extend (by norm_num) F x.val
  rw [extend_on_phase (by norm_num) F x]
  dsimp [F]
  simp [phaseComponent,h x]
  rfl


set_option maxHeartbeats 700000 in
theorem normalized_chain_cannot_lose_both_ends (N : ℕ) (ε : ℕ→ℝ)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hε : ∀ n, 0        ≤        ε n ∧ ε n        ≤        1)
    (A D : ℝ) (hA : 0        ≤        A) (hD : 0        ≤        D)
    (f : ℕ→ℝ→State N) (a d : ℕ→Site N→ℝ→ℝ)
    (haC : ∀ n i, Continuous (a n i)) (hdC : ∀ n i, Continuous (d n i))
    (ha : ∀ n i t, t∈Icc (0:ℝ) 1 → |a n i t|        ≤        A)
    (hd : ∀ n i t, t∈Icc (0:ℝ) 1 → |d n i t|        ≤        D)
    (hinit : ∀ n, ‖f n 0‖=1)
    (hstep : ∀ n t, t∈Icc (0:ℝ) 1 →
       HasDerivAt (f n) (chainRhs (ε n) (fun i => a n i t) (fun i => d n i t) (f n t)) t)
    (hend : Tendsto (fun n => EndWindow (f n)) atTop (𝓝 0)) : False := by
  obtain ⟨b,φ,hφ,hb⟩ := normalized_flow_has_compact_subsequence f
    (fun n t => chainRhs (ε n) (fun i => a n i t) (fun i => d n i t) (f n t))
    (A+D+3) (by positivity) (fun n => (hinit n).le) hstep
    (fun n t ht => chainRhs_bound (hε n).1 (hε n).2 hA hD _ _
      (fun i => ha n i t ht) (fun i => hd n i t ht) _)
  let B : ℕ→BoundedContinuousFunction Time (State N) := fun n =>
     BoundedContinuousFunction.mkOfCompact
       ⟨fun t => f (φ n) t, continuousOn_iff_continuous_restrict.mp
         (fun t ht => (hstep (φ n) t ht).continuousAt.continuousWithinAt)⟩
  have hB : Tendsto B atTop (𝓝 b) := hb
  let z (n : ℕ) (i : Site N) := phaseComponent i false (B n)
  let w (n : ℕ) (i : Site N) := phaseComponent i true (B n)
  let Z (i : Site N) := phaseComponent i false b
  let W (i : Site N) := phaseComponent i true b
  have hz (i : Site N) : Tendsto (fun n => z n i) atTop (𝓝 (Z i)) :=
    (phaseComponent_continuous i false).continuousAt.tendsto.comp hB
  have hw (i : Site N) : Tendsto (fun n => w n i) atTop (𝓝 (W i)) :=
    (phaseComponent_continuous i true).continuousAt.tendsto.comp hB
  have hOf (n : ℕ) (t : Time) : B n t=f (φ n) t.val := rfl
  let h : ℕ→ℝ := ε ∘ φ
  have hh : Tendsto h atTop (𝓝 0) := hε0.comp hφ.tendsto_atTop
  let ac (n : ℕ) (i : Site N) := phaseOf (a (φ n) i) (haC (φ n) i)
  let dc (n : ℕ) (i : Site N) := phaseOf (d (φ n) i) (hdC (φ n) i)
  have hc (n : ℕ) : ∀ i, ‖ac n i‖       ≤       A ∧ ‖dc n i‖       ≤       D := fun i =>
    ⟨phaseOf_norm_bound _ _ _ hA (ha (φ n) i), phaseOf_norm_bound _ _ _ hD (hd (φ n) i)⟩
  have hfcont (n : ℕ) (i : Site N) (β : Bool) :
      ContinuousOn (fun t => component i β (f (φ n) t)) (Icc (0:ℝ) 1) :=
    (component i β).continuous.comp_continuousOn fun t ht =>
      (hstep (φ n) t ht).continuousAt.continuousWithinAt
  have hph (n : ℕ) (i : Site N) :
      z n i = J (w n i) + Cst (z n i zTime) := by
    -- A compact interval extension gives the same FTC calculation without
    -- imposing any behavior of the trajectory outside that interval.
    ext x
    have hA0 : ∀ t∈uIcc 0 x.val, HasDerivAt (fun r => (f (φ n) r).1 i)
        (extend (by norm_num) (w n i) t) t := by
      intro t ht
      rw [uIcc_of_le x.prop.1] at ht
      let y : Time := ⟨t,ht.1,ht.2.trans x.prop.2⟩
      rw [extend_on_phase (by norm_num) (w n i) y]
      exact (component i false).hasFDerivAt.comp_hasDerivAt t (hstep (φ n) t y.prop)
    have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt hA0
      ((extend_cont (by norm_num) (w n i)).intervalIntegrable _ _)
    change (f (φ n) x.val).1 i = (∫ t in 0..x.val, extend (by norm_num) (w n i) t)+(f (φ n) 0).1 i
    linarith
  have hwh (n : ℕ) (i : Site N) :
      w n i =
        J (-(ac n i*z n i)+lCoeff (h n) i • z n (leftSite i)+rCoeff (h n) i • z n (rightSite i)
          -dc n i*w n i) + Cst (w n i zTime) := by
    let F : P := -(ac n i*z n i)+lCoeff (h n) i • z n (leftSite i)+rCoeff (h n) i • z n (rightSite i)
          -dc n i*w n i
    ext x
    have hA0 : ∀ t∈uIcc 0 x.val, HasDerivAt (fun r => (f (φ n) r).2 i)
        (extend (by norm_num) F t) t := by
      intro t ht
      rw [uIcc_of_le x.prop.1] at ht
      let y : Time := ⟨t,ht.1,ht.2.trans x.prop.2⟩
      rw [extend_on_phase (by norm_num) F y]
      exact (component i true).hasFDerivAt.comp_hasDerivAt t (hstep (φ n) t y.prop)
    have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt hA0
      ((extend_cont (by norm_num) F).intervalIntegrable _ _)
    change (f (φ n) x.val).2 i = (∫ t in 0..x.val, extend (by norm_num) F t)+(f (φ n) 0).2 i
    linarith
  have hW0 (i : Site N) (hZ : Z i=0) : W i=0 :=
    limit_derivative_zero_if_value_zero (hz i) (hw i) (fun n => hph n i) hZ
  have hLimitMeasure : ((J ((Z (firstSite N))^2)) eTime+
      (J ((Z (lastSite N))^2)) eTime)=0 := by
    have ev : Continuous (fun p : P => p eTime) := continuous_eval_const _
    have uj : Continuous (fun p : P => (J (p^2)) eTime) := ev.comp
      ((J : P→L[ℝ] P).continuous.comp (continuous_id.pow 2))
    have hμ := (uj.continuousAt.tendsto.comp (hz (firstSite N))).add
      (uj.continuousAt.tendsto.comp (hz (lastSite N)))
    exact tendsto_nhds_unique (hμ.congr fun n => (phase_measure_agrees _ (B n) (hOf n)).symm)
      (hend.comp hφ.tendsto_atTop)
  have hsquare (p : P) : 0        ≤        (J (p^2)) eTime := by
    change 0        ≤        ∫ t in (0:ℝ)..1, extend (by norm_num) (p^2) t
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t _
    change 0        ≤        (p (Set.projIcc 0 1 (by norm_num) t))^2
    positivity
  have hZboth : Z (firstSite N)=0 ∧ Z (lastSite N)=0 := by
    constructor <;> apply phase_square_integral_zero <;> rw [←pow_two]
    · linarith only [hLimitMeasure,hsquare (Z (firstSite N)),hsquare (Z (lastSite N))]
    · linarith only [hLimitMeasure,hsquare (Z (lastSite N)),hsquare (Z (firstSite N))]
  have hZall := phase_all_zero_of_inward_propagation Z hZboth.1 hZboth.2
    (fun i hi hz0 => limit_neighbor_zero h A D
      (by simpa [hW0 i hz0] using hw i) (by simpa [hz0] using hz i)
      (hz (rightSite i)) (hz (leftSite i)) hh (fun n => (hc n i).1) (fun n => (hc n i).2)
      (fun n => lCoeff (h n) i)
      (fun n => by change |lCoeff (h n) i|      ≤      (h n)^2; rw [lCoeff_later _ _ (by omega)]; split <;> simp [abs_of_nonneg (sq_nonneg (h n)),sq_nonneg])
      (fun n => by simpa [rCoeff_one (h n) i hi] using hwh n i))
    (fun i hip hi hz0 => limit_neighbor_zero h A D
      (by simpa [hW0 i hz0] using hw i) (by simpa [hz0] using hz i)
      (hz (leftSite i)) (hz (rightSite i)) hh (fun n => (hc n i).1) (fun n => (hc n i).2)
      (fun n => rCoeff (h n) i)
      (fun n => by change |rCoeff (h n) i|      ≤      (h n)^2; rw [rCoeff_earlier _ _ (by omega)]; split <;> simp [abs_of_nonneg (sq_nonneg (h n)),sq_nonneg])
      (fun n => by
        have hg := hwh n i
        rw [lCoeff_one (h n) i hi hip,one_smul] at hg
        refine hg.trans (congrArg (fun p : P => p+Cst (w n i zTime)) (congrArg (fun p : P => J p) ?_))
        abel))
  have hzero : b zTime=0 := by
    apply Prod.ext <;> funext i
    · exact congrArg (fun q : P => q zTime) (hZall i)
    · exact congrArg (fun q : P => q zTime) (hW0 i (hZall i))
  have hbNorm := ((BoundedContinuousFunction.continuous_eval_const (x:=zTime)).continuousAt.tendsto.comp hB).norm
  have hbNorm1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 (‖b zTime‖)) :=
    hbNorm.congr fun n => hinit (φ n)
  exact (one_ne_zero : (1:ℝ)≠0) (by rw [←norm_zero (E:=State N),←hzero]; exact tendsto_nhds_unique tendsto_const_nhds hbNorm1)


noncomputable def initialSquare {N : ℕ} (x : State N) : ℝ :=
  ∑ i : Site N, ((x.1 i)^2+(x.2 i)^2)

theorem initialSquare_le {N : ℕ} (x : State N) :
    initialSquare x       ≤       (2*((N+1 : ℕ):ℝ))*‖x‖^2 := by
  unfold initialSquare
  calc
    _       ≤       ∑ _ : Site N, (2:ℝ)*‖x‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      have h1 := component_norm_le i false x
      have h2 := component_norm_le i true x
      simp only [component_false,component_true,Real.norm_eq_abs] at h1 h2
      have h3 := pow_le_pow_left₀ (abs_nonneg (x.1 i)) h1 2
      have h4 := pow_le_pow_left₀ (abs_nonneg (x.2 i)) h2 2
      rw [sq_abs] at h3 h4
      linarith
    _ = _ := by simp [Site]; ring

theorem chainRhs_smul {N : ℕ} (ε : ℝ) (a d : Site N→ℝ) (c : ℝ) (x : State N) :
    chainRhs ε a d (c • x) = c • chainRhs ε a d x := by
  apply Prod.ext
  · rfl
  · funext i
    change -(a i*(c*x.1 i))+lCoeff ε i*(c*x.1 (leftSite i))+
      rCoeff ε i*(c*x.1 (rightSite i))-d i*(c*x.2 i) =
      c*(-(a i*x.1 i)+lCoeff ε i*x.1 (leftSite i)+rCoeff ε i*x.1 (rightSite i)-d i*x.2 i)
    ring

theorem endpoint_window_scale {N : ℕ} (u : ℝ→State N) (b : ℝ) :
    EndWindow (fun t => b • u t) = b^2*EndWindow u := by
  unfold EndWindow
  rw [←intervalIntegral.integral_const_mul]
  congr 1
  funext t
  change (b*(u t).1 (firstSite N))^2+(b*(u t).1 (lastSite N))^2 =
    b^2*((u t).1 (firstSite N)^2+(u t).1 (lastSite N)^2)
  ring

set_option maxHeartbeats 500000 in
/-- The actual weighted finite chain, uniformly under bounded continuous
diagonal and friction coefficients; Part I, §2, equation (7). -/
theorem uniform_two_end_observability_eq7 (N : ℕ) (A D : ℝ) (hA : 0       ≤       A) (hD : 0       ≤       D) :
    ∃ ρ > (0:ℝ), ∃ c > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε       ≤       1 → ε       ≤       ρ →
      ∀ (f : ℝ→State N) (a d : Site N→ℝ→ℝ),
      (∀ i, Continuous (a i)) → (∀ i, Continuous (d i)) →
      (∀ i t, t∈Icc (0:ℝ) 1 → |a i t|      ≤      A) → (∀ i t, t∈Icc (0:ℝ) 1 → |d i t|      ≤      D) →
      (∀ t∈Icc (0:ℝ) 1, HasDerivAt f
        (chainRhs ε (fun i => a i t) (fun i => d i t) (f t)) t) →
      c*initialSquare (f 0)       ≤       EndWindow f := by
  suffices H : ∃ ρ > (0:ℝ), ∃ c > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε       ≤       1 → ε       ≤       ρ →
      ∀ (f : ℝ→State N) (a d : Site N→ℝ→ℝ),
      (∀ i, Continuous (a i)) → (∀ i, Continuous (d i)) →
      (∀ i t, t∈Icc (0:ℝ) 1 → |a i t|      ≤      A) → (∀ i t, t∈Icc (0:ℝ) 1 → |d i t|      ≤      D) →
      (∀ t∈Icc (0:ℝ) 1, HasDerivAt f
        (chainRhs ε (fun i => a i t) (fun i => d i t) (f t)) t) →
      c*‖f 0‖^2       ≤       EndWindow f by
    obtain ⟨ρ,hρ,c,hc,h⟩ := H
    have hp : 0 < (2*((N+1 : ℕ):ℝ)) := by positivity
    refine ⟨ρ,hρ,c/(2*((N+1 : ℕ):ℝ)),div_pos hc hp,?_⟩
    intro ε hε hε1 hr f a d ha hd hab hdb hs
    have hmul := mul_le_mul_of_nonneg_left (initialSquare_le (f 0)) (div_nonneg hc.le hp.le)
    refine hmul.trans ?_
    rw [←mul_assoc,div_mul_cancel₀ _ hp.ne']
    exact h ε hε hε1 hr f a d ha hd hab hdb hs
  by_contra contra
  push_neg at contra
  let r (n : ℕ) : ℝ := 1/(n+1)
  have hr0 n : 0<r n := by dsimp [r]; positivity
  have hrt : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose ε hε hε1 hερ f a d haC hdC ha hd hf hbad using
    (fun n : ℕ => contra (r n) (hr0 n) (r n) (hr0 n))
  have hn n : 0<‖f n 0‖ := by
    by_contra H
    have Hz : ‖f n 0‖=0 := le_antisymm (not_lt.mp H) (norm_nonneg _)
    have hh := hbad n
    rw [Hz,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] at hh
    exact (not_lt.mpr (endpoint_window_nonneg (f n))) hh
  let g (n : ℕ) (t : ℝ) := ‖f n 0‖⁻¹ • f n t
  have hg0 n : ‖g n 0‖=1 := by
    unfold g
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hn n).le),inv_mul_cancel₀ (hn n).ne']
  have hge (n : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivAt (g n) (chainRhs (ε n) (fun i => a n i t) (fun i => d n i t) (g n t)) t := by
    dsimp [g]
    rw [chainRhs_smul]
    exact (hf n t ht).const_smul (‖f n 0‖⁻¹ : ℝ)
  have hgObs n : EndWindow (g n)       ≤       r n := by
    unfold g
    rw [endpoint_window_scale]
    have hh := mul_le_mul_of_nonneg_left (hbad n).le (by positivity : 0      ≤      (‖f n 0‖⁻¹)^2)
    calc
      _       ≤       ‖f n 0‖⁻¹ ^2*(r n*‖f n 0‖^2) := hh
      _ = _ := by rw [mul_left_comm,←mul_pow,inv_mul_cancel₀ (hn n).ne',one_pow,mul_one]
  have hObs : Tendsto (fun n => EndWindow (g n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => endpoint_window_nonneg _) hgObs hrt
  have hεt : Tendsto ε atTop (𝓝 0) := squeeze_zero (fun n => (hε n).le) hερ hrt
  exact normalized_chain_cannot_lose_both_ends N ε hεt (fun n => ⟨(hε n).le,hε1 n⟩)
    A D hA hD g a d haC hdC ha hd hg0 hge hObs


def physicalLeft {N : ℕ} (i : Site N) (x : Site N→ℝ) : ℝ :=
  if i.val=0 then 0 else x (leftSite i)
def physicalRight {N : ℕ} (i : Site N) (x : Site N→ℝ) : ℝ :=
  if i.val=N then 0 else x (rightSite i)
noncomputable def scaledVelocity {N : ℕ} (ε : ℝ) (y v : Site N→ℝ) : State N :=
  (fun i => ε^(depth N i)*y i, fun i => ε^(depth N i)*v i)
noncomputable def pinning (k x : ℝ) : ℝ := |x|^(2*k-2)*x
noncomputable def diagonal {N : ℕ} (k ε : ℝ) (i : Site N) (x : ℝ) : ℝ :=
  (2*k-2+1)*|x|^(2*k-2)+ε*pathDeg N i
noncomputable def bath {N : ℕ} (τ : ℝ) (θ : Site N→ℝ) (i : Site N) : ℝ :=
  if i.val=0 ∨ i.val=N then τ*θ i else 0

theorem scaling_left {N : ℕ} (ε : ℝ) (i : Site N) (u : Site N→ℝ) :
    ε^(depth N i)*(ε*physicalLeft i u) =
      lCoeff ε i * (ε^(depth N (leftSite i))*u (leftSite i)) := by
  unfold physicalLeft lCoeff
  split
  · simp
  · exact rescale_neighbor ε _ ((neighboring_depth_left (by omega) (by omega : i.val     ≤     N)).1)

theorem scaling_right {N : ℕ} (ε : ℝ) (i : Site N) (u : Site N→ℝ) :
    ε^(depth N i)*(ε*physicalRight i u) =
      rCoeff ε i * (ε^(depth N (rightSite i))*u (rightSite i)) := by
  unfold physicalRight rCoeff
  split
  · simp
  · have hi : i.val < N := by omega
    simpa [rightSite,dif_pos hi] using
      (rescale_neighbor ε (u (rightSite i)) ((neighboring_depth_right hi).1))

theorem derive_actual_weighted_eq6 {N : ℕ} (k ε τ : ℝ) (hk : 1<k)
    (θ : Site N→ℝ) (x y v : ℝ→Site N→ℝ)
    (hx : ∀ t∈Icc (0:ℝ) 1, ∀ i, HasDerivAt (fun s => x s i) (y t i) t)
    (hy : ∀ t∈Icc (0:ℝ) 1, ∀ i, HasDerivAt (fun s => y s i) (v t i) t)
    (hv : ∀ t∈Icc (0:ℝ) 1, ∀ i,
      (fun s => v s i) =ᶠ[𝓝 t] fun s => -pinning k (x s i)+
        ε*(physicalLeft i (x s)+physicalRight i (x s)-pathDeg N i*x s i)-bath τ θ i*y s i) :
    ∀ t∈Icc (0:ℝ) 1,
      HasDerivAt (fun s => scaledVelocity ε (y s) (v s))
        (chainRhs ε (fun i => diagonal k ε i (x t i)) (bath τ θ)
          (scaledVelocity ε (y t) (v t))) t := by
  intro t ht
  have hdp :=  HairerBreatherParam.derivative_pinning (2*k-2) (by linarith) 
  have hdq i : HasDerivAt (fun s => physicalLeft i (x s)) (physicalLeft i (y t)) t := by
    unfold physicalLeft
    split
    · exact hasDerivAt_const _ _
    · exact hx t ht _
  have hdr i : HasDerivAt (fun s => physicalRight i (x s)) (physicalRight i (y t)) t := by
    unfold physicalRight
    split
    · exact hasDerivAt_const _ _
    · exact hx t ht _
  have hW i : HasDerivAt (fun s => v s i)
        (-((2*k-2+1)*|x t i|^(2*k-2)*y t i)+
          ε*(physicalLeft i (y t)+physicalRight i (y t)-pathDeg N i*y t i)-bath τ θ i*v t i) t := by
    have hP := (hdp (x t i)).comp t (hx t ht i)
    exact ((hP.neg.add
      (((hdq i).add (hdr i)).sub ((hx t ht i).const_mul (pathDeg N i)) |>.const_mul ε)).sub
        ((hy t ht i).const_mul (bath τ θ i))).congr_of_eventuallyEq (hv t ht i)
  apply HasDerivAt.prodMk
  · apply hasDerivAt_pi.2
    exact fun i => (hy t ht i).const_mul _
  · apply hasDerivAt_pi.2
    intro i
    convert (hW i).const_mul (ε^(depth N i)) using 1
    change -(diagonal k ε i (x t i)*(ε^(depth N i)*y t i))+
          lCoeff ε i*(ε^(depth N (leftSite i))*y t (leftSite i))+
          rCoeff ε i*(ε^(depth N (rightSite i))*y t (rightSite i))-
          bath τ θ i*(ε^(depth N i)*v t i) =
      ε^(depth N i)*(-((2*k-2+1)*|x t i|^(2*k-2)*y t i)+
          ε*(physicalLeft i (y t)+physicalRight i (y t)-pathDeg N i*y t i)-bath τ θ i*v t i)
    rw [←scaling_left ε i (y t),←scaling_right ε i (y t)]
    unfold diagonal
    ring

theorem endpoint_window_unscaled {N : ℕ} (ε : ℝ) (y v : ℝ→Site N→ℝ) :
    EndWindow (fun t => scaledVelocity ε (y t) (v t)) = EndWindow (fun t => (y t,v t)) := by
  have h0 : depth N (firstSite N) = 0 := by simp [depth,firstSite]
  have hN : depth N (lastSite N) = 0 := by simp [depth,lastSite]
  simp [EndWindow,scaledVelocity,h0,hN]


noncomputable def scaledInitialEnergy {N : ℕ} (k ε : ℝ) (x y : Site N→ℝ) : ℝ :=
  (∑ i : Site N, ((y i)^2/2+|x i|^(2*k)/(2*k)))+
       (ε/2)*(∑ j : Fin N, (x j.succ-x j.castSucc)^2)

theorem small_shell_threshold (N : ℕ) (k : ℝ) (hk : 1<k) :
    ∃ η > (0:ℝ), ∀ ε : ℝ, 0     ≤     ε → ε     ≤     1 →
      ∀ x y : Site N→ℝ, (∀ i, |x i|    ≤    η) → (∀ i, |y i|    ≤    η) →
      scaledInitialEnergy k ε x y < 1/2 := by
  let G (r : ℝ) := (↑(N+1) : ℝ)*(r^2/2+r^(2*k)/(2*k))+(↑N : ℝ)*(2*r)^2/2
  have hk0 : 0 < 2*k := by linarith
  have hG : Continuous G := by
    dsimp [G]
    exact (continuous_const.mul ((continuous_id.pow 2 |>.div_const _).add
      ((Real.continuous_rpow_const hk0.le).div_const _))).add
        ((continuous_const.mul ((continuous_const.mul continuous_id).pow 2)).div_const _)
  have hG0 : G 0=0 := by simp [G,Real.zero_rpow hk0.ne']
  have hN : ∀ᶠ r in 𝓝[>] (0:ℝ), G r<1/2 :=
    (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (show Iio (1/2:ℝ)∈𝓝 (G 0) from by rw [hG0]; exact Iio_mem_nhds (by norm_num))
  obtain ⟨η,hη,hηG⟩ := (show ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0<r from self_mem_nhdsWithin).and hN |>.exists
  refine ⟨η,hη,?_⟩
  intro ε he he1 x y hx hy
  refine lt_of_le_of_lt ?_ hηG
  have hmain : (∑ i : Site N, ((y i)^2/2+|x i|^(2*k)/(2*k)))     ≤    
      (↑(N+1) : ℝ)*(η^2/2+η^(2*k)/(2*k)) := by
    calc
      _     ≤     ∑ i : Site N, (η^2/2+η^(2*k)/(2*k)) := by
        apply Finset.sum_le_sum
        intro i _
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
        rw [sq_abs] at h1
        exact add_le_add (by linarith) (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) (hx i) hk0.le) hk0.le)
      _ = _ := by simp [Site]; ring
  have hEdges : (∑ j : Fin N, (x j.succ-x j.castSucc)^2)    ≤    (↑N : ℝ)*(2*η)^2 := by
    calc
      _     ≤     ∑ _ : Fin N, (2*η)^2 := by
        apply Finset.sum_le_sum
        intro j _
        have hh := (abs_sub (x j.succ) (x j.castSucc)).trans
          (show |x j.succ|+|x j.castSucc|    ≤    2*η from by linarith [hx j.succ,hx j.castSucc])
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
      _ = _ := by simp
  have hs := mul_le_mul (show ε/2    ≤    (1:ℝ)/2 by linarith) hEdges
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  unfold scaledInitialEnergy
  dsimp [G]
  linarith

theorem initial_abs_pair_le_of_small {N : ℕ} (u : State N) {δ : ℝ}
    (hδ : 0    ≤    δ) (hs : initialSquare u < δ^2) (i : Site N) :
    |u.1 i|    ≤    δ ∧ |u.2 i|    ≤    δ := by
  have hsum := Finset.single_le_sum
    (f:=fun j : Site N => (u.1 j)^2+(u.2 j)^2)
    (fun j _ => by positivity) (Finset.mem_univ i)
  change (u.1 i)^2+(u.2 i)^2     ≤     initialSquare u at hsum
  constructor
  · by_contra e
    have hh := pow_lt_pow_left₀ (not_le.mp e) hδ (by norm_num : (2:ℕ)≠0)
    rw [sq_abs] at hh
    linarith [sq_nonneg (u.2 i)]
  · by_contra e
    have hh := pow_lt_pow_left₀ (not_le.mp e) hδ (by norm_num : (2:ℕ)≠0)
    rw [sq_abs] at hh
    linarith [sq_nonneg (u.1 i)]

theorem actual_shell_initial_lower {N : ℕ} (k M D : ℝ)
    (hk : 1<k) (hM : 0    ≤    M) (hD : 0    ≤    D) :
    ∃ ρ > (0:ℝ), ∃ δ > (0:ℝ), ∀ ε : ℝ, 0    ≤    ε → ε    ≤    1 → ε    ≤    ρ →
       ∀ x y v d : Site N→ℝ,
       (∀ i, |x i|    ≤    M) → (∀ i, |d i|    ≤    D) →
       (∀ i, v i = -pinning k (x i)+
         ε*(physicalLeft i x+physicalRight i x-pathDeg N i*x i)-d i*y i) →
       1/2    ≤    scaledInitialEnergy k ε x y → δ^2    ≤    initialSquare (y,v) := by
  obtain ⟨η,hη,h⟩ := small_shell_threshold N k hk
  let p := 2*k-2
  have hp : 0    ≤    p := by dsimp [p]; linarith
  let Q := η^p*η
  have hQ : 0<Q := by dsimp [Q]; positivity
  let δ := min η (Q/(4*(1+D)))
  let ρ := Q/(16*(M+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hδ' : (1+D)*δ    ≤    Q/4 := by
    have hh : δ     ≤     Q/(4*(1+D)) := min_le_right _ _
    have he := (le_div_iff₀ (show 0<4*(1+D) by positivity)).1 hh
    linarith
  have hρ' : ρ*4*M     ≤     Q/4 := by
    have hh : ρ*(16*(M+1))=Q := by dsimp [ρ]; field_simp
    nlinarith only [hh,hρ]
  have hδη : δ    ≤    η := min_le_left _ _
  refine ⟨ρ,hρ,δ,hδ,?_⟩
  intro ε he he1 heρ x y v d hx hd hv hE
  by_contra H
  have hsmall : ∀ i, |y i|    ≤    δ ∧ |v i|    ≤    δ :=
    fun i => initial_abs_pair_le_of_small (y,v) hδ.le (lt_of_not_ge H) i
  have hnear (i : Site N) : |x i|    ≤    η := by
    have hL : |physicalLeft i x|    ≤    M := by
      unfold physicalLeft
      split
      · simpa using hM
      · exact hx _
    have hR : |physicalRight i x|    ≤    M := by
      unfold physicalRight
      split
      · simpa using hM
      · exact hx _
    have hdeg : |pathDeg N i|    ≤    2 := by unfold pathDeg; split <;> norm_num
    let S := physicalLeft i x+physicalRight i x-pathDeg N i*x i
    have hS : |S|    ≤    4*M := by
      have hh := abs_sub (physicalLeft i x+physicalRight i x) (pathDeg N i*x i)
      rw [abs_mul] at hh
      have hhh := abs_add_le (physicalLeft i x) (physicalRight i x)
      have hh1 := mul_le_mul hdeg (hx i) (abs_nonneg _) (by norm_num : (0:ℝ)    ≤    2)
      change |physicalLeft i x+physicalRight i x-pathDeg N i*x i|    ≤    _
      linarith only [hh,hhh,hh1,hL,hR]
    have hpin : pinning k (x i) = ε*S-d i*y i-v i := by
      have he := hv i
      dsimp [S]
      linarith only [he]
    have hAbs : |pinning k (x i)|    ≤    Q/2 := by
      rw [hpin]
      have hTri := (abs_sub (ε*S-d i*y i) (v i)).trans
        (add_le_add_right (abs_sub (ε*S) (d i*y i)) _)
      rw [abs_mul,abs_mul,abs_of_nonneg he] at hTri
      have hEps := (mul_le_mul heρ hS (abs_nonneg _) hρ.le).trans_eq
        (by ring : ρ*(4*M)=ρ*4*M)
      have hDlt := mul_le_mul (hd i) (hsmall i).1 (abs_nonneg _) hD
      linarith only [hTri,hEps,hρ',hDlt,(hsmall i).2,hδ']
    by_contra C
    have hhx : η     ≤     |x i| := (not_le.mp C).le
    have hRpow := Real.rpow_le_rpow hη.le hhx hp
    have hQ' := mul_le_mul hRpow hhx hη.le (Real.rpow_nonneg (abs_nonneg _) p)
    have hp' : |pinning k (x i)|=|x i|^p*|x i| := by
      simp only [pinning,p,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [hp'] at hAbs
    change Q    ≤    _ at hQ'
    linarith
  have hEV := h ε he he1 x y hnear (fun i => (hsmall i).1.trans hδη)
  exact (not_lt_of_ge hE) hEV


theorem actual_shell_point_cap {N : ℕ} (k ε U : ℝ) (hk : 1<k) (he : 0   ≤   ε)
    (x y : Site N→ℝ) (hE : scaledInitialEnergy k ε x y   ≤   U) :
    ∀ i, |x i|   ≤   max 1 (2*k*U) := by
  intro i
  have hk0 : 0<2*k := by linarith
  have hSingle := Finset.single_le_sum
    (f:=fun j : Site N => (y j)^2/2+|x j|^(2*k)/(2*k))
    (fun j _ => by positivity) (Finset.mem_univ i)
  have hSpring : 0   ≤   (ε/2)*(∑ j : Fin N, (x j.succ-x j.castSucc)^2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold scaledInitialEnergy at hE
  have hh : |x i|^(2*k)/(2*k)   ≤   U := by linarith only [hE,hSpring,hSingle,sq_nonneg (y i)]
  by_cases h1 : |x i|   ≤   1
  · exact h1.trans (le_max_left _ _)
  · have hAbs : |x i|    ≤    |x i|^(2*k) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (not_le.mp h1).le
        (show (1:ℝ)   ≤   2*k by linarith)
    exact hAbs.trans (((div_le_iff₀ hk0).1 hh).trans
      (by rw [mul_comm]; exact le_max_right _ _))


def springLeft {N : ℕ} (i : Site N) (x : Site N→ℝ) : ℝ :=
  if i.val=0 then 0 else x (leftSite i)-x i
def springRight {N : ℕ} (i : Site N) (x : Site N→ℝ) : ℝ :=
  if i.val=N then 0 else x (rightSite i)-x i

theorem spring_force_split {N : ℕ} (hN : 0 < N) (i : Site N) (x : Site N→ℝ) :
    physicalLeft i x+physicalRight i x-pathDeg N i*x i = springLeft i x+springRight i x := by
  by_cases h0 : i.val=0 <;> by_cases h1 : i.val=N
  · omega
  · have hNo : (0:ℕ)≠N := by omega
    simp [physicalLeft,physicalRight,pathDeg,springLeft,springRight,h0,hNo]
  · simp [physicalLeft,physicalRight,pathDeg,springLeft,springRight,h1,hN.ne']
  · simp [physicalLeft,physicalRight,pathDeg,springLeft,springRight,h0,h1]; ring

theorem finite_spring_work {N : ℕ} (hN : 0 < N) (x y : Site N→ℝ) :
    ∑ i : Site N, y i*(physicalLeft i x+physicalRight i x-pathDeg N i*x i) =
      -(∑ j : Fin N, (x j.succ-x j.castSucc)*(y j.succ-y j.castSucc)) := by
  have hl : (∑ i : Site N, y i*springLeft i x) =
      ∑ j : Fin N, y j.succ*(x j.castSucc-x j.succ) := by
    rw [Fin.sum_univ_succ]
    simp only [springLeft,Fin.val_zero,if_true,mul_zero,zero_add]
    apply Finset.sum_congr rfl
    intro j _
    have hi : leftSite j.succ=j.castSucc := Fin.ext (by simp [leftSite])
    simp [hi]
  have hr : (∑ i : Site N, y i*springRight i x) =
      ∑ j : Fin N, y j.castSucc*(x j.succ-x j.castSucc) := by
    rw [Fin.sum_univ_castSucc]
    simp only [springRight,Fin.val_last,if_true,mul_zero,add_zero]
    apply Finset.sum_congr rfl
    intro j _
    have hj : j.val<N := j.isLt
    have hright : rightSite j.castSucc=j.succ := Fin.ext (by simp [rightSite,hj])
    rw [if_neg (show j.castSucc.val ≠ N from hj.ne),hright]
  simp_rw [spring_force_split hN,mul_add]
  rw [Finset.sum_add_distrib,hl,hr,←Finset.sum_add_distrib,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pinning_abs_identity (k x : ℝ) (hk : 1<k) : |x|^(2*k)/(2*k)=x*pinning k x/(2*k) := by
  unfold pinning
  have hmul : x*x=|x|^2 := by rw [sq_abs,pow_two]
  have h₁ : |x|^(2*k)=|x|^(2*k-2)*|x|^2 := by
    by_cases hz : x=0
    · subst x
      have hk0 : 2*k≠0 := by linarith
      rw [abs_zero,Real.zero_rpow hk0]
      norm_num
    · rw [←Real.rpow_natCast |x| 2,←Real.rpow_add (abs_pos.mpr hz)]
      congr 1
      norm_num
  by_cases hk : k=0
  · simp [hk]
  · rw [h₁,←hmul]
    congr 1
    ring

theorem pinning_energy_derivative (k x : ℝ) (hk : 1<k) :
    HasDerivAt (fun q : ℝ => |q|^(2*k)/(2*k)) (pinning k x) x := by
  have hd := HairerBreatherParam.derivative_pinning (2*k-2) (by linarith) x
  simp_rw [fun q => pinning_abs_identity k q hk]
  have h := ((hasDerivAt_id x).mul hd).div_const (2*k)
  change HasDerivAt (fun q => q*pinning k q/(2*k))
    ((1*pinning k x+x*((2*k-2+1)*|x|^(2*k-2)))/(2*k)) x at h
  convert h using 1
  unfold pinning
  have h0 : 2*k≠0 := by linarith
  field_simp
  ring

theorem exact_scaled_energy_identity {N : ℕ} (hN : 0 < N) (k ε τ : ℝ) (hk : 1<k)
    (θ : Site N→ℝ) (x y v : ℝ→Site N→ℝ) (t : ℝ)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (y t i) t)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (v t i) t)
    (hv : ∀ i, v t i = -pinning k (x t i)+
        ε*(physicalLeft i (x t)+physicalRight i (x t)-pathDeg N i*x t i)-bath τ θ i*y t i) :
    HasDerivAt (fun s => scaledInitialEnergy k ε (x s) (y s))
       (-(∑ i : Site N, bath τ θ i*(y t i)^2)) t := by
  have hD (i : Site N) : HasDerivAt (fun s => (y s i)^2/2+|x s i|^(2*k)/(2*k))
      (y t i*v t i+pinning k (x t i)*y t i) t := by
    convert ((((hy i).pow 2).div_const 2).add
          ((pinning_energy_derivative k (x t i) hk).comp t (hx i))) using 1
    norm_num
    ring
  have hS (j : Fin N) : HasDerivAt (fun s => (x s j.succ-x s j.castSucc)^2)
      (2*((x t j.succ-x t j.castSucc)*(y t j.succ-y t j.castSucc))) t := by
    convert (((hx j.succ).sub (hx j.castSucc)).pow 2) using 1
    norm_num
    ring
  have hout := (HasDerivAt.sum (u:=Finset.univ) fun i _ => hD i).add
    ((HasDerivAt.sum (u:=Finset.univ) fun j _ => hS j).const_mul (ε/2))
  convert hout using 1
  · funext s
    simp only [scaledInitialEnergy,Pi.add_apply,Finset.sum_apply]
  have hj (i : Site N) : y t i*v t i+pinning k (x t i)*y t i =
     ε*(y t i*(physicalLeft i (x t)+physicalRight i (x t)-pathDeg N i*x t i))-
       bath τ θ i*(y t i)^2 := by rw [hv i]; ring
  change -(∑ i : Site N, bath τ θ i*(y t i)^2) =
    (∑ i : Site N, (y t i*v t i+pinning k (x t i)*y t i)) +
      (ε/2)*(∑ j : Fin N, 2*((x t j.succ-x t j.castSucc)*(y t j.succ-y t j.castSucc)))
  simp_rw [hj]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,finite_spring_work hN,←Finset.mul_sum]
  ring

theorem scaledEnergy_nonnegative {N : ℕ} (k ε : ℝ) (hk : 1<k) (he : 0  ≤  ε)
    (x y : Site N→ℝ) : 0  ≤  scaledInitialEnergy k ε x y := by
  have hk0 : 0<2*k := by linarith
  unfold scaledInitialEnergy
  exact add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem scaledEnergy_kinetic_lower {N : ℕ} (k ε : ℝ) (hk : 1<k) (he : 0  ≤  ε)
    (x y : Site N→ℝ) : (∑ i : Site N, (y i)^2)  ≤  2*scaledInitialEnergy k ε x y := by
  have hk0 : 0<2*k := by linarith
  have hC : 0  ≤  (ε/2)*(∑ j : Fin N, (x j.succ-x j.castSucc)^2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hP : 0  ≤  (∑ i : Site N, |x i|^(2*k)/(2*k)) := Finset.sum_nonneg fun _ _ => by positivity
  unfold scaledInitialEnergy
  rw [Finset.sum_add_distrib,←Finset.sum_div]
  linarith

theorem actual_energy_cap {N : ℕ} (hN : 0 < N) (k ε τ Θ : ℝ) (hk : 1<k)
    (he : 0  ≤  ε) (hτ : 0  ≤  τ) (_hτ1 : τ  ≤  1) (hΘ : 0  ≤  Θ) (θ : Site N→ℝ)
    (hθ : ∀ i, |θ i|  ≤  Θ) (x y v : ℝ→Site N→ℝ)
    (hx : ∀ t∈Icc (0:ℝ) 1, ∀ i, HasDerivAt (fun s => x s i) (y t i) t)
    (hy : ∀ t∈Icc (0:ℝ) 1, ∀ i, HasDerivAt (fun s => y s i) (v t i) t)
    (hv : ∀ t∈Icc (0:ℝ) 1, ∀ i, v t i = -pinning k (x t i)+
          ε*(physicalLeft i (x t)+physicalRight i (x t)-pathDeg N i*x t i)-bath τ θ i*y t i)
    (hInit : scaledInitialEnergy k ε (x 0) (y 0)  ≤  2) :
    ∀ t∈Icc (0:ℝ) 1, scaledInitialEnergy k ε (x t) (y t)  ≤  2*Real.exp (2*τ*Θ) := by
  let H t := scaledInitialEnergy k ε (x t) (y t)
  let dH t := -(∑ i : Site N, bath τ θ i*(y t i)^2)
  have hEq (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt H (dH t) t :=
    exact_scaled_energy_identity hN k ε τ hk θ x y v t (hx t ht) (hy t ht) (hv t ht)
  have hNpos t : 0  ≤  H t := scaledEnergy_nonnegative k ε hk he _ _
  have hB i : |bath τ θ i|  ≤  τ*Θ := by
    unfold bath
    split
    · rw [abs_mul,abs_of_nonneg hτ]
      exact mul_le_mul_of_nonneg_left (hθ i) hτ
    · simpa using mul_nonneg hτ hΘ
  have hDB (t : ℝ) : ‖dH t‖   ≤   (2*τ*Θ)*‖H t‖ + 0 := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hNpos t),add_zero]
    unfold dH
    rw [abs_neg]
    calc
      _   ≤   ∑ i : Site N, |bath τ θ i*(y t i)^2| := Finset.abs_sum_le_sum_abs _ _
      _   ≤   (τ*Θ)*(∑ i : Site N, (y t i)^2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (sq_nonneg (y t i))]
        exact mul_le_mul_of_nonneg_right (hB i) (sq_nonneg _)
      _   ≤   _ := (mul_le_mul_of_nonneg_left (scaledEnergy_kinetic_lower k ε hk he _ _)
        (mul_nonneg hτ hΘ)).trans_eq (by dsimp [H]; ring)
  intro t ht
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le (δ:=2)
    (fun t ht => (hEq t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hEq t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt)
    (by rw [Real.norm_eq_abs,abs_of_nonneg (hNpos 0)]; exact hInit)
    (fun t _ => hDB t) t ht
  rw [gronwallBound_ε0,Real.norm_eq_abs,abs_of_nonneg (hNpos _),sub_zero] at hG
  exact hG.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (show 0≤2*τ*Θ by positivity) ht.2)) (by norm_num))

/-- Part I §2 equation (8), following the actual equations (5) and (6).
The energy ceiling is the preceding deterministic energy-identity input. -/
theorem uniform_actual_window_dissipation_eq8 (N : ℕ) (k U Θ : ℝ)
    (hk : 1<k) (hΘ : 0   ≤   Θ) :
    ∃ ρ > (0:ℝ), ∃ c > (0:ℝ), ∀ ε τ : ℝ, 0 < ε → ε   ≤   1 → ε   ≤   ρ → 0   ≤   τ → τ   ≤   1 →
       ∀ (θ : Site N→ℝ) (x y v : ℝ→Site N→ℝ), (∀ i, |θ i|   ≤   Θ) →
       (∀ i, Continuous (fun t => x t i)) →
       (∀ t∈Icc (0:ℝ) 1, ∀ i, HasDerivAt (fun s => x s i) (y t i) t) →
       (∀ t∈Icc (0:ℝ) 1, ∀ i, HasDerivAt (fun s => y s i) (v t i) t) →
       (∀ t∈Icc (0:ℝ) 1, ∀ i,
          (fun s => v s i) =ᶠ[𝓝 t] fun s => -pinning k (x s i)+
            ε*(physicalLeft i (x s)+physicalRight i (x s)-pathDeg N i*x s i)-bath τ θ i*y s i) →
       (∀ t∈Icc (0:ℝ) 1, scaledInitialEnergy k ε (x t) (y t)   ≤   U) →
       1/2   ≤   scaledInitialEnergy k ε (x 0) (y 0) →
       c*ε^(2*(N/2))    ≤    EndWindow (fun t => (y t,v t)) := by
  let M := max 1 (2*k*U)
  let p := 2*k-2
  have hp : 0   ≤   p := by dsimp [p]; linarith
  have hM : 0   ≤   M := zero_le_one.trans (le_max_left _ _)
  let A := (p+1)*M^p+2
  have hA : 0   ≤   A := by dsimp [A]; positivity
  obtain ⟨ρ0,hρ0,c,hc,hObs⟩ := uniform_two_end_observability_eq7 N A Θ hA hΘ
  obtain ⟨ρ1,hρ1,δ,hδ,hE0⟩ := actual_shell_initial_lower (N:=N) k M Θ hk hM hΘ
  refine ⟨min ρ0 ρ1,lt_min hρ0 hρ1,c*δ^2,by positivity,?_⟩
  intro ε τ he he1 hr hτ hτ1 θ x y v hθ hxC hx hy hv hcap hInit
  have hi0 : (0:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have hxM (t : ℝ) (ht : t∈Icc (0:ℝ) 1) := actual_shell_point_cap k ε U hk he.le _ _ (hcap t ht)
  have hd : ∀ i, |bath τ θ i|   ≤   Θ := by
    intro i
    unfold bath
    split
    · rw [abs_mul,abs_of_nonneg hτ]
      exact (mul_le_mul hτ1 (hθ i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simpa using hΘ
  have hdC : ∀ i : Site N, Continuous (fun _ : ℝ => bath τ θ i) := fun _ => continuous_const
  have haC (i : Site N) : Continuous (fun t => diagonal k ε i (x t i)) := by
    dsimp [diagonal]
    exact (continuous_const.mul ((hxC i).abs.rpow_const (fun _ => Or.inr hp))).add continuous_const
  have ha (i : Site N) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      |diagonal k ε i (x t i)|   ≤   A := by
    have hDeg : 0   ≤   pathDeg N i ∧ pathDeg N i   ≤   2 := by unfold pathDeg; split <;> norm_num
    have hp1 : 0   ≤   p+1 := by linarith
    have h1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (hxM t ht i) hp) hp1
    have h2 := mul_le_mul he1 hDeg.2 hDeg.1 zero_le_one
    change |(p+1)*|x t i|^p+ε*pathDeg N i|   ≤   A
    rw [abs_of_nonneg (add_nonneg (mul_nonneg hp1 (Real.rpow_nonneg (abs_nonneg _) _)) (mul_nonneg he.le hDeg.1))]
    dsimp [A]
    linarith
  have hv0 (i : Site N) := (hv 0 hi0 i).eq_of_nhds
  have hL := hE0 ε he.le he1 (hr.trans (min_le_right _ _))
    (x 0) (y 0) (v 0) (bath τ θ) (hxM 0 hi0) hd hv0 hInit
  have hW := rescale_dissipation_coordinates N ε he he1 (y 0) (v 0)
  have hBig : δ^2*ε^(2*(N/2))   ≤   initialSquare (scaledVelocity ε (y 0) (v 0)) := by
    calc
      _    ≤    ε^(2*(N/2))*initialSquare (y 0,v 0) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hL (pow_nonneg he.le _)
      _    ≤    _ := hW
  have hEnd := hObs ε he he1 (hr.trans (min_le_left _ _))
    (fun t => scaledVelocity ε (y t) (v t))
    (fun i t => diagonal k ε i (x t i)) (fun i _ => bath τ θ i)
    haC hdC ha (fun i _ _ => hd i) (derive_actual_weighted_eq6 k ε τ hk θ x y v hx hy hv)
  rw [endpoint_window_unscaled] at hEnd
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hBig hc.le).trans hEnd

/-- Deterministic dissipation on the original scaled-energy shell: equation (8)
with no assumed confinement or initial velocity floor. -/
theorem actual_hairer_mattingly_two_end_dissipation (N : ℕ) (hN : 0 < N)
    (k Θ : ℝ) (hk : 1<k) (hΘ : 0 ≤ Θ) :
    ∃ ρ > (0:ℝ), ∃ c > (0:ℝ), ∀ ε τ : ℝ, 0 < ε → ε ≤ 1 → ε ≤ ρ → 0 ≤ τ → τ ≤ 1 →
       ∀ (θ : Site N→ℝ) (x y v : ℝ→Site N→ℝ), (∀ i, |θ i| ≤ Θ) →
       (∀ i, Continuous (fun t => x t i)) →
       (∀ t∈Icc (0:ℝ) 1, ∀ i, HasDerivAt (fun s => x s i) (y t i) t) →
       (∀ t∈Icc (0:ℝ) 1, ∀ i, HasDerivAt (fun s => y s i) (v t i) t) →
       (∀ t∈Icc (0:ℝ) 1, ∀ i,
          (fun s => v s i) =ᶠ[𝓝 t] fun s => -pinning k (x s i)+
            ε*(physicalLeft i (x s)+physicalRight i (x s)-pathDeg N i*x s i)-bath τ θ i*y s i) →
       scaledInitialEnergy k ε (x 0) (y 0)∈Icc (1/2:ℝ) 2 →
       c*ε^(2*(N/2))  ≤  EndWindow (fun t => (y t,v t)) := by
  obtain ⟨ρ,hρ,c,hc,h⟩ := uniform_actual_window_dissipation_eq8 N k (2*Real.exp (2*Θ)) Θ hk hΘ
  refine ⟨ρ,hρ,c,hc,?_⟩
  intro ε τ he he1 hr hτ hτ1 θ x y v hθ hxC hx hy hv hI
  have hcap := actual_energy_cap hN k ε τ Θ hk he.le hτ hτ1 hΘ θ hθ x y v hx hy
    (fun t ht i => (hv t ht i).eq_of_nhds) hI.2
  have hExp : 2*Real.exp (2*τ*Θ)  ≤  2*Real.exp (2*Θ) := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hτ1 hΘ])) (by norm_num)
  exact h ε τ he he1 hr hτ hτ1 θ x y v hθ hxC hx hy hv
    (fun t ht => (hcap t ht).trans hExp) hI.1

end HairerObserve
