import MZCutoffFirstPassDraft
import MZTimeJetMapDraft
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.Elementwise ComplexOrder Interval Matrix
namespace MZResidue.Gram
set_option maxHeartbeats 1200000
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

noncomputable def modeInput (P : Finset ℂ) (R : P → Mat) (p : P) (t : ℝ) : Mat :=
  Complex.exp (p.val*(t:ℂ)) • R p

noncomputable def modeOutput (C : ℝ → Mat) (P : Finset ℂ) (R : P → Mat) (p : P) (s : ℝ) : Mat :=
  firstPassTriangle C (modeInput P R p) s

theorem modeOutput_ordered_convolution (C : ℝ → Mat) (P : Finset ℂ)
    (R : P → Mat) (p : P) (s : ℝ) :
    modeOutput C P R p s = forwardMatrix (forwardMatrix C (modeInput P R p)) C s := by
  have hInner (x : ℝ) : (∫ y : ℝ in 0..x,C (x-y)*modeInput P R p y) =
      forwardMatrix C (modeInput P R p) x := by
    symm
    unfold forwardMatrix
    calc
      _ = ∫ y : ℝ in (0:ℝ)..x,(fun v : ℝ => C (x-v)*modeInput P R p v) (x-y) := by
        apply intervalIntegral.integral_congr
        intro y _
        dsimp only
        rw [show x-(x-y)=y by ring]
      _ = _ := by rw [intervalIntegral.integral_comp_sub_left
        (fun v : ℝ => C (x-v)*modeInput P R p v) x,sub_self,sub_zero]
  change (∫ x in (0:ℝ)..s,(∫ y in (0:ℝ)..x,C (x-y)*modeInput P R p y)*C (s-x)) =
    ∫ x in (0:ℝ)..s,forwardMatrix C (modeInput P R p) x*C (s-x)
  simp_rw [hInner]

private theorem modeInput_continuous (P : Finset ℂ) (R : P → Mat) (p : P) :
    Continuous (modeInput P R p) := by unfold modeInput; fun_prop

theorem firstPassTriangle_continuousOn {C F : ℝ → Mat} (hC : ContinuousOn C (Ici 0))
    (hF : ContinuousOn F (Ici 0)) :
    ContinuousOn (firstPassTriangle C F) (Ici 0) := by
  let Ce := fun t => C (max 0 t)
  let Fe := fun t => F (max 0 t)
  have hCe : Continuous Ce :=
    hC.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  have hFe : Continuous Fe :=
    hF.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  let Q := fun x : ℝ => ∫ y : ℝ in 0..x, Ce (x-y)*Fe y
  have hQ : Continuous Q := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_id
    exact (hCe.comp (continuous_fst.sub continuous_snd)).mul (hFe.comp continuous_snd)
  have hA : Continuous (Function.uncurry (fun s x : ℝ => Q x*Ce (s-x))) :=
    (hQ.comp continuous_snd).mul (hCe.comp (continuous_fst.sub continuous_snd))
  have hh : Continuous (fun s : ℝ => ∫ x : ℝ in 0..s,Q x*Ce (s-x)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hA continuous_id
  apply hh.continuousOn.congr
  intro s hs
  unfold firstPassTriangle
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hs] at hx
  have hCe' : Ce (s-x)=C (s-x) := by simp [Ce,max_eq_right (sub_nonneg.mpr hx.2)]
  change (∫ y in (0:ℝ)..x,C (x-y)*F y)*C (s-x)=Q x*Ce (s-x)
  rw [hCe']
  congr 1
  unfold Q
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hx.1] at hy
  simp [Ce,Fe,max_eq_right hy.1,max_eq_right (sub_nonneg.mpr hy.2)]

private theorem firstPassTriangle_smul (C F : ℝ → Mat) (a : ℂ) (s : ℝ) :
    firstPassTriangle C (fun t => a • F t) s = a • firstPassTriangle C F s := by
  unfold firstPassTriangle
  simp only [Matrix.mul_smul,intervalIntegral.integral_smul,Matrix.smul_mul]

theorem phase_modes (C : ℝ → Mat) (P : Finset ℂ) (R : P → Mat) (θ : P → ℂ)
    (hC : ContinuousOn C (Ici 0)) (s : ℝ) (hs : 0≤s) :
    firstPassTriangle C (phaseFamily P R θ) s = ∑ j : P, θ j • modeOutput C P R j s := by
  have hPhase : phaseFamily P R θ = fun t => ∑ j : P, θ j • modeInput P R j t := by
    funext t
    simp [phaseFamily,modeInput,smul_smul]
  rw [hPhase]
  change firstPassTriangle C (fun t => ∑ j ∈ Finset.univ, θ j • modeInput P R j t) s = _
  have hCsum (S : Finset P) : ContinuousOn (fun t => ∑ j ∈ S, θ j • modeInput P R j t) (Ici 0) :=
    (continuous_finset_sum _ fun j _ => continuous_const.smul (modeInput_continuous _ _ _)).continuousOn
  have H (S : Finset P) : firstPassTriangle C (fun t => ∑ j ∈ S, θ j • modeInput P R j t) s =
      ∑ j ∈ S, θ j • modeOutput C P R j s := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [firstPassTriangle]
    | insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      rw [firstPassTriangle_add C _ _ s hs hC
          ((continuous_const.smul (modeInput_continuous P R j)).continuousOn) (hCsum S),
        firstPassTriangle_smul,ih] <;> rfl
  exact H Finset.univ

noncomputable def hsPair (A B : Mat) : ℂ := ∑ i, ∑ j, star (A i j) * B i j

noncomputable def hsSq (A : Mat) : ℝ := ∑ i, ∑ j, ‖A i j‖^2

theorem hsPair_trace (A B : Mat) : hsPair A B = Matrix.trace (Aᴴ * B) := by
  unfold hsPair Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

theorem hsSq_nonneg (A : Mat) : 0≤hsSq A := by unfold hsSq; positivity

theorem hsSq_pos {A : Mat} (hA : A≠0) : 0<hsSq A := by
  have he : ∃ i j,A i j≠0 := by
    by_contra! hn; apply hA; ext i j; exact hn i j
  obtain ⟨i,j,hj⟩ := he
  unfold hsSq
  exact (sq_pos_of_pos (norm_pos_iff.mpr hj)).trans_le
    ((Finset.single_le_sum (f := fun l => ‖A i l‖^2) (fun _ _ => by positivity) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun l => ∑ k, ‖A l k‖^2) (fun _ _ => by positivity) (Finset.mem_univ i)))

noncomputable def gramMatrix (S : ℝ) (C : ℝ → Mat) (P : Finset ℂ) (R : P → Mat) : Matrix P P ℂ :=
  Matrix.of fun j k => ∫ s in (0:ℝ)..S, hsPair (modeOutput C P R j s) (modeOutput C P R k s)

private theorem hsPair_star (A B : Mat) : star (hsPair A B)=hsPair B A := by
  simp only [hsPair,star_sum,star_mul,star_star,mul_comm]

private theorem hsPair_cont (A B : ℝ → Mat) (S : Set ℝ) (hA : ContinuousOn A S)
    (hB : ContinuousOn B S) : ContinuousOn (fun s => hsPair (A s) (B s)) S := by
  unfold hsPair
  exact continuousOn_finset_sum _ (fun i _ => continuousOn_finset_sum _ (fun j _ =>
    (((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hA).star.mul
      (((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hB)))

theorem gramMatrix_hermitian (S : ℝ) (C : ℝ → Mat) (P : Finset ℂ) (R : P → Mat)
    (hS : 0≤S) (hC : ContinuousOn C (Ici 0)) : (gramMatrix S C P R).IsHermitian := by
  change (gramMatrix S C P R)ᴴ = gramMatrix S C P R
  ext j k
  change star (∫ s in (0:ℝ)..S,hsPair (modeOutput C P R k s) (modeOutput C P R j s)) =
    ∫ s in (0:ℝ)..S,hsPair (modeOutput C P R j s) (modeOutput C P R k s)
  have hL (p : P) : ContinuousOn (modeOutput C P R p) (Icc 0 S) :=
    (firstPassTriangle_continuousOn hC (modeInput_continuous P R p).continuousOn).mono
      (fun s hs => hs.1)
  change Complex.conjCLE.toContinuousLinearMap
      (∫ s in (0:ℝ)..S,hsPair (modeOutput C P R k s) (modeOutput C P R j s)) =
    ∫ s in (0:ℝ)..S,hsPair (modeOutput C P R j s) (modeOutput C P R k s)
  rw [←Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
    ((hsPair_cont _ _ _ (hL k) (hL j)).intervalIntegrable_of_Icc hS)]
  apply intervalIntegral.integral_congr
  intro s _
  exact hsPair_star _ _

private theorem hsPair_self (A : Mat) : hsPair A A = (hsSq A:ℂ) := by
  unfold hsPair hsSq
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simpa [Complex.star_def] using Complex.conj_mul' (A i j)

private theorem hsPair_linear_combo {J : Type*} [Fintype J] (c : J → ℂ) (L : J → Mat) :
    hsPair (∑ j, c j • L j) (∑ j, c j • L j) =
      ∑ j, ∑ k, (star (c j)*c k)*hsPair (L j) (L k) := by
  classical
  let Q := fun (j k : J) (i l : I) => (star (c j)*c k)*(star (L j i l)*L k i l)
  calc
    _ = ∑ i, ∑ l, ∑ j, ∑ k, Q j k i l := by
      unfold hsPair
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      simp_rw [star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      dsimp [Q]
      ring
    _ = ∑ i, ∑ j, ∑ l, ∑ k, Q j k i l := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ j, ∑ i, ∑ l, ∑ k, Q j k i l := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, ∑ l, Q j k i l := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ j, ∑ k, ∑ i, ∑ l, Q j k i l := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = _ := by simp [Q,hsPair,Finset.mul_sum]

theorem exact_gram_quadratic (S : ℝ) (C : ℝ → Mat) (P : Finset ℂ) (R : P → Mat)
    (hS : 0≤S) (hC : ContinuousOn C (Ici 0)) (θ : P → ℂ) :
    star θ ⬝ᵥ (gramMatrix S C P R *ᵥ θ) =
      Complex.ofReal (∫ s in (0:ℝ)..S, hsSq (firstPassTriangle C (phaseFamily P R θ) s)) := by
  classical
  let L := modeOutput C P R
  let f := fun s => firstPassTriangle C (phaseFamily P R θ) s
  have hcθ : Continuous (phaseFamily P R θ) := by unfold phaseFamily; fun_prop
  have hF : ContinuousOn f (Icc 0 S) :=
    (firstPassTriangle_continuousOn hC hcθ.continuousOn).mono fun s hs => hs.1
  have hL (p : P) : ContinuousOn (L p) (Icc 0 S) :=
    (firstPassTriangle_continuousOn hC (modeInput_continuous P R p).continuousOn).mono fun s hs => hs.1
  have hLjk (j k : P) : ContinuousOn (fun s => (star (θ j)*θ k)*hsPair (L j s) (L k s)) (Icc 0 S) :=
    continuousOn_const.mul (hsPair_cont _ _ _ (hL j) (hL k))
  have hfC : IntervalIntegrable (fun s => hsSq (f s)) volume 0 S := by
    apply ContinuousOn.intervalIntegrable_of_Icc hS
    unfold hsSq
    exact continuousOn_finset_sum _ (fun i _ => continuousOn_finset_sum _ (fun j _ =>
      ((((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hF).norm).pow 2))
  calc
    _ = ∑ j : P, ∑ k : P, ∫ s in (0:ℝ)..S, (star (θ j)*θ k)*hsPair (L j s) (L k s) := by
      simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,Pi.star_apply,
        gramMatrix,Matrix.of_apply,intervalIntegral.integral_const_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∫ s in (0:ℝ)..S, ∑ j : P, ∑ k : P, (star (θ j)*θ k)*hsPair (L j s) (L k s) := by
      rw [intervalIntegral.integral_finset_sum
        (fun j _ => (continuousOn_finset_sum _ fun k _ => hLjk j k).intervalIntegrable_of_Icc hS)]
      apply Finset.sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_finset_sum (fun k _ => (hLjk j k).intervalIntegrable_of_Icc hS)]
    _ = ∫ s in (0:ℝ)..S, (hsSq (f s):ℂ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hS] at hs
      dsimp only
      rw [show f s=∑ j : P, θ j • L j s from phase_modes C P R θ hC s hs.1,
        ←hsPair_self,hsPair_linear_combo]
    _ = _ := Complex.ofRealCLM.intervalIntegral_comp_comm hfC

theorem gramMatrix_posDef (S : ℝ) (C : ℝ → Mat) (P : Finset ℂ) (R : P → Mat)
    (hS : 0<S) (hC : ContinuousOn C (Ici 0)) (hC₀ : C 0=1)
    (hR : ∀ p : P,R p≠0) : (gramMatrix S C P R).PosDef := by
  refine ⟨gramMatrix_hermitian S C P R hS.le hC,?_⟩
  intro θ hθ
  rw [exact_gram_quadratic S C P R hS.le hC θ]
  apply Complex.zero_lt_real.mpr
  let f := fun s => firstPassTriangle C (phaseFamily P R θ) s
  let w := fun s => hsSq (f s)
  have hθ1 : ∃ j : P, θ j≠0 := by
    by_contra! hh; apply hθ; funext j; exact hh j
  obtain ⟨j,hj⟩ := hθ1
  obtain ⟨s,hs,hn⟩ := actual_first_passage_mode_nonzero P R θ
    ⟨j,smul_ne_zero hj (hR j)⟩ C hC hC₀ (S/2) (by positivity)
  have hs0 : 0<s := lt_of_le_of_ne hs.1 (fun h => by
    subst s; simp [firstPassTriangle] at hn)
  have hsS : s<S := hs.2.trans_lt (by linarith)
  have hp : 0<w s := hsSq_pos (norm_pos_iff.mp hn)
  have hcθ : Continuous (phaseFamily P R θ) := by unfold phaseFamily; fun_prop
  have hcF : ContinuousOn f (Icc 0 S) :=
    (firstPassTriangle_continuousOn hC hcθ.continuousOn).mono fun u hu => hu.1
  have hc : ContinuousOn w (Icc 0 S) := by
    unfold w hsSq
    exact continuousOn_finset_sum _ (fun i _ => continuousOn_finset_sum _ (fun k _ =>
      ((((continuous_apply k).comp (continuous_apply i)).comp_continuousOn hcF).norm).pow 2))
  have hwi : IntervalIntegrable w volume 0 S := hc.intervalIntegrable_of_Icc hS.le
  have hca : ContinuousAt w s := hc.continuousAt (Icc_mem_nhds hs0 hsS)
  have hpos : {u | 0<w u} ∩ Ioo 0 S ∈ 𝓝 s :=
    inter_mem (hca.preimage_mem_nhds (Ioi_mem_nhds hp)) (Ioo_mem_nhds hs0 hsS)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hpos
  apply (intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun t => hsSq_nonneg (f t)) hwi).mpr
  refine ⟨hS,(Metric.measure_ball_pos volume s hε).trans_le (measure_mono ?_)⟩
  intro t ht
  exact ⟨Function.mem_support.mpr ((hball ht).1.ne'),Ioo_subset_Ioc_self (hball ht).2⟩


/-- The least actual eigenvalue has the asserted quadratic-form lower bound. -/
theorem smallest_eigen_bound {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (A : Matrix J J ℂ) (hA : A.PosDef) :
    ∃ lam : ℝ, 0<lam ∧ (∃ j,lam=hA.1.eigenvalues j) ∧
      (∀ j,lam≤hA.1.eigenvalues j) ∧ ∀ c : J → ℂ,
      lam * (∑ j,‖c j‖^2) ≤ (star c ⬝ᵥ (A *ᵥ c)).re := by
  classical
  let E := Finset.univ.image hA.1.eigenvalues
  have hE : E.Nonempty := Finset.univ_nonempty.image _
  let lam := E.min' hE
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp (Finset.min'_mem E hE)
  have hlo (k : J) : lam≤hA.1.eigenvalues k := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
  have helam : lam=hA.1.eigenvalues j := he.symm
  refine ⟨lam,?_,⟨j,helam⟩,hlo,?_⟩
  · rw [helam]; exact hA.eigenvalues_pos j
  let U : Matrix J J ℂ := hA.1.eigenvectorUnitary
  have hU : U * star U=1 := (Matrix.mem_unitaryGroup_iff).mp hA.1.eigenvectorUnitary.property
  let D := Matrix.diagonal (fun i => ((hA.1.eigenvalues i - lam : ℝ):ℂ))
  have hD : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i => by
    apply Complex.zero_le_real.mpr
    exact sub_nonneg.mpr (hlo i)
  have hS : A-(lam:ℂ) • 1= U*D*star U := by
    have hd : D = Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) - (lam:ℂ) • 1 := by
      ext i j
      by_cases hij : i=j
      · subst j; simp [D,Matrix.one_apply]
      · simp [D,Matrix.diagonal_apply,Matrix.one_apply,hij]
    rw [hd,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,hU]
    exact congrArg (fun x : Matrix J J ℂ => x-(lam:ℂ) • 1) hA.1.spectral_theorem
  have hp : (A-(lam:ℂ) • 1).PosSemidef := by
    rw [hS,Matrix.star_eq_conjTranspose]
    exact hD.mul_mul_conjTranspose_same U
  intro c
  have hx := hp.re_dotProduct_nonneg c
  change 0 ≤ (star c ⬝ᵥ ((A-(lam:ℂ) • 1) *ᵥ c)).re at hx
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,smul_eq_mul,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hx
  have heq : (star c ⬝ᵥ c).re = ∑ j, ‖c j‖^2 := by
    unfold dotProduct
    simp only [Complex.re_sum,Pi.star_apply,Complex.star_def,Complex.conj_mul',
      ←Complex.ofReal_pow,Complex.ofReal_re]
  rw [heq] at hx
  exact sub_nonneg.mp hx

local notation "E" => EuclideanSpace ℂ I
local notation "asOp" => TimeJet.timeJetToOp

private theorem op_column (A : Mat) (j : I) :
    asOp A (e j) = WithLp.toLp 2 (fun i => A i j) := by
  rw [TimeJet.timeJetToOp_apply,e,EuclideanSpace.basisFun_apply]
  change Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) A (WithLp.toLp 2 (Pi.single j 1)) = _
  rw [Matrix.toEuclideanCLM_toLp]
  congr 1
  funext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]

theorem hsSq_le_operator (A : Mat) : hsSq A ≤ (Fintype.card I:ℝ)*‖asOp A‖^2 := by
  have hcol (j : I) : ∑ i, ‖A i j‖^2 ≤ ‖asOp A‖^2 := by
    have hh := (asOp A).le_opNorm (e j)
    rw [show ‖(e j : E)‖=1 from (EuclideanSpace.basisFun I ℂ).orthonormal.1 j,
      mul_one] at hh
    have hp := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rwa [op_column,EuclideanSpace.norm_sq_eq] at hp
  unfold hsSq
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum (fun j _ => hcol j)).trans_eq (by simp)

end MZResidue.Gram
