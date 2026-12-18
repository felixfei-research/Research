import MZCorrectedPicardDraft
import Mathlib.Analysis.Normed.Group.FunctionSeries

open Set MeasureTheory Filter
open scoped Topology BigOperators Matrix.Norms.Elementwise ComplexOrder
namespace MZResidue.Corrected
set_option maxHeartbeats 1800000

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

private noncomputable def cutoffWeight (z : ℂ) (f : ℝ → Mat) (t : ℝ) : Mat :=
  Complex.exp (-z*(t:ℂ)) • f t

private theorem cutoff_weight_integrable {f : ℝ → Mat} {M γ : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (h : ∀ t>0, ‖f t‖≤M*Real.exp (-γ*t))
    (z : ℂ) (hz : 0<γ+z.re) : IntegrableOn (cutoffWeight z f) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (a := -(γ+z.re)) (by linarith) 0).const_mul M).mono' ?_ ?_
  · exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable).smul hf
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold cutoffWeight
    rw [norm_smul,Complex.norm_exp]
    simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    have q := mul_le_mul_of_nonneg_left (h t ht) (Real.exp_nonneg (-z.re*t))
    rw [show -(γ+z.re)*t=-z.re*t+ -γ*t by ring,Real.exp_add]
    exact q.trans_eq (by ring)

private theorem vectorLaplace_constant (D : Mat) (z : ℂ) (hz : 0<z.re) :
    vectorLaplace (fun _ => D) z = z⁻¹ • D := by
  unfold vectorLaplace
  rw [integral_smul_const, integral_exp_mul_complex_Ioi (show (-z).re<0 by simp [hz])]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div,one_div]
  rw [←inv_neg,neg_neg]

private noncomputable def cutoffMulL : Mat →L[ℝ] Mat →L[ℝ] Mat :=
  (LinearMap.mul ℝ Mat).mkContinuous₂ (Fintype.card I:ℝ) (fun A B =>
    (mat_norm_mul_dim A B).trans_eq (by ring))

@[simp] private theorem cutoffMulL_apply (A B : Mat) : cutoffMulL A B=A*B := rfl

private theorem weight_forward_cutoff (F G : ℝ → Mat) (z : ℂ) (t : ℝ) :
    cutoffWeight z (forwardMatrix F G) t =
      ∫ s : ℝ in 0..t,cutoffMulL (cutoffWeight z F s) (cutoffWeight z G (t-s)) := by
  unfold cutoffWeight forwardMatrix
  rw [←intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [cutoffMulL_apply,Matrix.smul_mul,Matrix.mul_smul,smul_smul,←Complex.exp_add,Complex.ofReal_sub]
  congr 2
  ring

private theorem cutoff_forward_int (F G : ℝ → Mat) (z : ℂ)
    (hF : IntegrableOn (cutoffWeight z F) (Ioi 0))
    (hG : IntegrableOn (cutoffWeight z G) (Ioi 0)) :
    IntegrableOn (cutoffWeight z (forwardMatrix F G)) (Ioi 0) := by
  have h := integrable_posConvolution (μ := volume) (ν := volume) hF hG cutoffMulL
  apply h.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro t ht
  rw [weight_forward_cutoff,posConvolution,indicator_of_mem ht]

private theorem vectorLaplace_add_cutoff (F G : ℝ → Mat) (z : ℂ)
    (hF : IntegrableOn (cutoffWeight z F) (Ioi 0))
    (hG : IntegrableOn (cutoffWeight z G) (Ioi 0)) :
    vectorLaplace (fun t => F t+G t) z = vectorLaplace F z+vectorLaplace G z := by
  change (∫ t : ℝ in Ioi 0, cutoffWeight z (fun t => F t+G t) t) =
    (∫ t : ℝ in Ioi 0, cutoffWeight z F t)+(∫ t : ℝ in Ioi 0, cutoffWeight z G t)
  simpa only [cutoffWeight,smul_add] using integral_add hF hG

private theorem vectorLaplace_sub_cutoff (F G : ℝ → Mat) (z : ℂ)
    (hF : IntegrableOn (cutoffWeight z F) (Ioi 0))
    (hG : IntegrableOn (cutoffWeight z G) (Ioi 0)) :
    vectorLaplace (fun t => F t-G t) z = vectorLaplace F z-vectorLaplace G z := by
  change (∫ t : ℝ in Ioi 0, cutoffWeight z (fun t => F t-G t) t) =
    (∫ t : ℝ in Ioi 0, cutoffWeight z F t)-(∫ t : ℝ in Ioi 0, cutoffWeight z G t)
  simpa only [cutoffWeight,smul_sub] using integral_sub hF hG

private theorem weight_const_integrable (D : Mat) (z : ℂ) (hz : 0<z.re) :
    IntegrableOn (cutoffWeight z (fun _ => D)) (Ioi 0) := by
  apply cutoff_weight_integrable (M := ‖D‖) (γ := 0) continuous_const.aestronglyMeasurable
  · intro t ht
    simp
  · simpa

private theorem integrable_weight_sub (z : ℂ) {A B : ℝ → Mat}
    (hA : IntegrableOn (cutoffWeight z A) (Ioi 0))
    (hB : IntegrableOn (cutoffWeight z B) (Ioi 0)) :
    IntegrableOn (cutoffWeight z (fun t => A t-B t)) (Ioi 0) := by
  have hh : IntegrableOn (fun t => cutoffWeight z A t-cutoffWeight z B t) (Ioi 0) := hA.sub hB
  apply hh.congr_fun ?_ measurableSet_Ioi
  intro t _
  change Complex.exp (-z*(t:ℂ)) • A t-Complex.exp (-z*(t:ℂ)) • B t =
    Complex.exp (-z*(t:ℂ)) • (A t-B t)
  rw [smul_sub]

private theorem integrable_weight_add (z : ℂ) {A B : ℝ → Mat}
    (hA : IntegrableOn (cutoffWeight z A) (Ioi 0))
    (hB : IntegrableOn (cutoffWeight z B) (Ioi 0)) :
    IntegrableOn (cutoffWeight z (fun t => A t+B t)) (Ioi 0) := by
  have hh : IntegrableOn (fun t => cutoffWeight z A t+cutoffWeight z B t) (Ioi 0) := hA.add hB
  apply hh.congr_fun ?_ measurableSet_Ioi
  intro t _
  change Complex.exp (-z*(t:ℂ)) • A t+Complex.exp (-z*(t:ℂ)) • B t =
    Complex.exp (-z*(t:ℂ)) • (A t+B t)
  rw [smul_add]

private theorem forward_cont_positive (A C : ℝ → Mat)
    (hA : Continuous A) (hC : ContinuousOn C (Ici 0)) :
    ContinuousOn (forwardMatrix A C) (Ici 0) := by
  let Ce := fun t => C (max 0 t)
  have hCe : Continuous Ce :=
    hC.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left 0 t)
  have hpar : Continuous (Function.uncurry (fun t s : ℝ => A s*Ce (t-s))) :=
    (hA.comp continuous_snd).mul (hCe.comp (continuous_fst.sub continuous_snd))
  have haux : Continuous (forwardMatrix A Ce) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hpar continuous_id
  apply haux.continuousOn.congr
  intro t ht
  unfold forwardMatrix
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  simp [Ce,max_eq_right (sub_nonneg.mpr hs.2)]

/-- Recover the actual integrated equation from the constructed ordered variation.
The original symbol, not the desired corrected symbol or solution, is the input. -/
theorem integrated_of_ordered_variation (C X K tail : ℝ → Mat) (D : Mat)
    (B : ℝ → Mat) (Q : ℝ) (hB : Continuous B)
    (hBdef : ∀ t≥0, B t = D-forwardMatrix (fun s => K s-tail s) (fun _ => (1:Mat)) t)
    (hX : ContinuousOn X (Ici 0))
    (hint : ∀ z : ℂ, Q<z.re → IntegrableOn (cutoffWeight z C) (Ioi 0) ∧
      IntegrableOn (cutoffWeight z X) (Ioi 0) ∧
      IntegrableOn (cutoffWeight z K) (Ioi 0) ∧ IntegrableOn (cutoffWeight z tail) (Ioi 0))
    (hSym : ∀ z : ℂ,0<z.re →
      vectorLaplace K z = (vectorLaplace C z)⁻¹-z • (1:Mat)+D)
    (hDet : ∀ z : ℂ,0<z.re → (vectorLaplace C z).det≠0)
    (hvar : ∀ t≥0, X t=C t+forwardMatrix (forwardMatrix C tail) X t) :
    ∀ t≥0,X t=1+forwardMatrix B X t := by
  let L := fun s => K s-tail s
  let V := forwardMatrix B X
  let res := fun t => X t-((1:Mat)+V t)
  have hrc : ContinuousOn res (Ici 0) :=
    hX.sub (continuousOn_const.add (forward_cont_positive B X hB hX))
  have hInt (z : ℂ) (hz : 0<z.re) (hQ : Q<z.re) :
      IntegrableOn (cutoffWeight z res) (Ioi 0) ∧ vectorLaplace res z=0 := by
    obtain ⟨ic,ix,ik,it⟩ := hint z hQ
    have il : IntegrableOn (cutoffWeight z L) (Ioi 0) :=
      integrable_weight_sub z ik it
    have i₁ := weight_const_integrable (1:Mat) z hz
    have iD := weight_const_integrable D z hz
    have iF := cutoff_forward_int L (fun _ => (1:Mat)) z il i₁
    have ib : IntegrableOn (cutoffWeight z B) (Ioi 0) := by
      have ii : IntegrableOn (cutoffWeight z (fun t => D-forwardMatrix L (fun _ => (1:Mat)) t)) (Ioi 0) :=
        integrable_weight_sub z iD iF
      apply ii.congr_fun ?_ measurableSet_Ioi
      intro t ht
      simp only [cutoffWeight,hBdef t ht.le,L]
    have iv := cutoff_forward_int B X z ib ix
    have ia : IntegrableOn (cutoffWeight z (fun t => (1:Mat)+V t)) (Ioi 0) :=
      integrable_weight_add z i₁ iv
    constructor
    · exact integrable_weight_sub z ix ia
    let G := vectorLaplace C z
    let Y := vectorLaplace X z
    let J := vectorLaplace tail z
    let Ls := vectorLaplace L z
    have ict := cutoff_forward_int C tail z ic it
    have ictx := cutoff_forward_int (forwardMatrix C tail) X z ict ix
    have hy : Y=G+(G*J)*Y := by
      dsimp [Y]
      calc
        _ = vectorLaplace (fun t => C t+forwardMatrix (forwardMatrix C tail) X t) z := by
          unfold vectorLaplace
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          dsimp only
          rw [hvar t ht.le]
        _ = _ := by
          rw [vectorLaplace_add_cutoff _ _ z ic ictx,actual_laplace_forward _ _ z ict ix,
            actual_laplace_forward _ _ z ic it]
    have hz0 : z≠0 := fun H => by simp [H] at hz
    have hh := congrArg (fun A : Mat => G⁻¹*A) hy
    change G⁻¹*Y=G⁻¹*(G+(G*J)*Y) at hh
    have hiG : G⁻¹*G=1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hDet z hz))
    rw [mul_add,hiG,←mul_assoc G⁻¹ (G*J) Y,←mul_assoc G⁻¹ G J,hiG,one_mul] at hh
    have hL : Ls=G⁻¹-z • (1:Mat)+D-J := by
      dsimp only [Ls,L,G,J]
      rw [vectorLaplace_sub_cutoff _ _ z ik it,hSym z hz]
    have hZ : z • Y=(1:Mat)+(D-Ls)*Y := by
      rw [hL,show D-(G⁻¹-z • (1:Mat)+D-J)=z • (1:Mat)+J-G⁻¹ by abel]
      rw [sub_mul,add_mul,Matrix.smul_mul,one_mul,hh]
      abel
    have hLb : vectorLaplace B z = z⁻¹ • (D-Ls) := by
      calc
        _ = vectorLaplace (fun t => D-forwardMatrix L (fun _ => (1:Mat)) t) z := by
          unfold vectorLaplace
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          dsimp only
          rw [hBdef t ht.le]
        _ = _ := by
          rw [vectorLaplace_sub_cutoff _ _ z iD iF,actual_laplace_forward _ _ z il i₁,
        vectorLaplace_constant _ z hz,vectorLaplace_constant _ z hz,
            Matrix.mul_smul,mul_one,smul_sub]
    have hy' := congrArg (fun A : Mat => z⁻¹ • A) hZ
    change z⁻¹ • (z • Y)=z⁻¹ • ((1:Mat)+(D-Ls)*Y) at hy'
    rw [smul_smul,inv_mul_cancel₀ hz0,one_smul,smul_add] at hy'
    change vectorLaplace (fun t => X t-((1:Mat)+V t)) z=0
    rw [vectorLaplace_sub_cutoff _ _ z ix ia,vectorLaplace_add_cutoff _ _ z i₁ iv,
      vectorLaplace_constant _ z hz]
    rw [actual_laplace_forward _ _ z ib ix,hLb,Matrix.smul_mul]
    exact sub_eq_zero.mpr hy'
  let δ := max 1 (Q+1)
  have hδ : 0<δ := zero_lt_one.trans_le (le_max_left _ _)
  have hδQ : Q<δ := (show Q<Q+1 by linarith).trans_le (le_max_right _ _)
  have hi := (hInt (δ:ℂ) (by simpa) (by simpa)).1
  have hx : ∀ t>0,res t=0 := laplace_unique_positive_time res δ hi
    (hrc.mono Ioi_subset_Ici_self) (fun y =>
      (hInt _ (by simpa [Complex.add_re] using hδ) (by simpa [Complex.add_re] using hδQ)).2)
  have hz : EqOn res (fun _ => (0:Mat)) (Ici 0) :=
    (show EqOn res (fun _ => (0:Mat)) (Ioi 0) from fun t ht => hx t ht).of_subset_closure
      hrc continuousOn_const Ioi_subset_Ici_self (by rw [closure_Ioi])
  intro t ht
  exact sub_eq_zero.mp (hz ht)
private theorem cutoff_measurable {K : ℝ → Mat} (hK : Continuous K) (τ : ℝ) :
    AEStronglyMeasurable (sharpCutoffKernel K τ) :=
  hK.aestronglyMeasurable.indicator measurableSet_Iic

private theorem cutoff_integral_split (K : ℝ → Mat) (hK : Continuous K)
    (τ t : ℝ) (hτ : 0≤τ) (ht : 0≤t) :
    (∫ s : ℝ in (0:ℝ)..t, sharpCutoffKernel K τ s) = ∫ s : ℝ in (0:ℝ)..min t τ,K s := by
  by_cases h : t≤τ
  · rw [min_eq_left h]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    exact indicator_of_mem (show s∈Iic τ from hs.2.trans h) K
  · have hle := (lt_of_not_ge h).le
    rw [min_eq_right hle, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hτ]
    have hset : (Ioc (0:ℝ) t) ∩ Iic τ = Ioc (0:ℝ) τ := by
      ext s
      simp only [mem_inter_iff,mem_Ioc,mem_Iic]
      exact ⟨fun hs => ⟨hs.1.1,hs.2⟩,fun hs => ⟨⟨hs.1,hs.2.trans hle⟩,hs.2⟩⟩
    unfold sharpCutoffKernel
    rw [setIntegral_indicator measurableSet_Iic,hset]

private theorem integrated_cutoff_eq (K : ℝ → Mat) (hK : Continuous K) (D : Mat)
    (τ t : ℝ) (hτ : 0≤τ) (ht : 0≤t) :
    cutoffIntegratedKernel K D τ t =
      D-forwardMatrix (sharpCutoffKernel K τ) (fun _ => (1:Mat)) t := by
  unfold cutoffIntegratedKernel forwardMatrix
  simp_rw [mul_one]
  rw [cutoff_integral_split K hK τ t hτ ht]

private theorem cutoff_weight_bound (K : ℝ → Mat) (hK : Continuous K) (τ M : ℝ)
    (hM : 0≤M) (hb : ∀ t>0, ‖K t‖≤M) (z : ℂ) (hz : 0<z.re) :
    IntegrableOn (cutoffWeight z (sharpCutoffKernel K τ)) (Ioi 0) := by
  apply cutoff_weight_integrable (M := M) (γ := 0) ((cutoff_measurable hK τ).restrict)
  · intro t ht
    by_cases h : t≤τ
    · simpa [sharpCutoffKernel,indicator_of_mem (show t∈Iic τ from h)] using hb t ht
    · simp [sharpCutoffKernel,indicator_of_notMem (show t∉Iic τ from h),hM]
  · simpa

private theorem discarded_eq_indicator (K : ℝ → Mat) (τ : ℝ) :
    discardedKernel K τ = (Ioi τ).indicator K := by
  funext s
  unfold discardedKernel sharpCutoffKernel
  by_cases h : s≤τ
  · rw [indicator_of_mem (show s∈Iic τ from h),indicator_of_notMem (show s∉Ioi τ from not_lt_of_ge h),sub_self]
  · rw [indicator_of_notMem (show s∉Iic τ from h), indicator_of_mem (show s∈Ioi τ from lt_of_not_ge h),sub_zero]


private theorem integral_iterateWeight (q N t : ℝ) (n : ℕ) :
    (∫ s : ℝ in 0..t, q*(N*((q*(t-s))^n/(n.factorial:ℝ)))) =
      N*((q*t)^(n+1)/((n+1).factorial:ℝ)) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => q*(N*((q*u)^n/(n.factorial:ℝ)))) t]
  simp only [sub_self,sub_zero,mul_pow]
  have e (u : ℝ) : q * (N * (q^n*u^n/(n.factorial:ℝ))) =
      (q*N*q^n/(n.factorial:ℝ))*u^n := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_succ,pow_succ']
  have hne : (n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn : (n:ℝ)+1≠0 := by positivity
  field_simp

private theorem local_supremum_integrated {B C X : ℝ → Mat} (hB : Continuous B)
    (hC : ContinuousOn C (Ici 0)) (hX : ContinuousOn X (Ici 0))
    (h_eqC : ∀ t≥0, C t=1+forwardMatrix B C t)
    (h_eqX : ∀ t≥0, X t=1+forwardMatrix B X t) :
    ∀ t≥0, C t=X t := by
  intro T hT
  let δ := fun t => C t-X t
  have hcδ : ContinuousOn δ (Ici 0) := hC.sub hX
  have hd (t : ℝ) (ht : 0≤t) : δ t=forwardMatrix B δ t := by
    unfold δ
    rw [h_eqC t ht,h_eqX t ht]
    have hI (f : ℝ → Mat) (hf : ContinuousOn f (Ici 0)) :
        IntervalIntegrable (fun s => B s * f (t-s)) volume 0 t := by
      apply ContinuousOn.intervalIntegrable_of_Icc ht
      exact hB.continuousOn.mul
        (hf.comp (continuous_const.sub continuous_id).continuousOn (fun x hx => sub_nonneg.mpr hx.2))
    unfold forwardMatrix
    simp_rw [Matrix.mul_sub]
    rw [intervalIntegral.integral_sub (hI C hC) (hI X hX)]
    abel
  obtain ⟨p,hp,hM⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) T).Nonempty from ⟨0,le_rfl,hT⟩) (hB.norm.continuousOn)
  obtain ⟨v,hv,hN⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) T).Nonempty from ⟨0,le_rfl,hT⟩) ((hcδ.mono (fun s hs => hs.1)).norm)
  let M := ‖B p‖
  let N := ‖δ v‖
  let q := (Fintype.card I:ℝ)*M
  have hM₀ : 0≤M := norm_nonneg _
  have hN₀ : 0≤N := norm_nonneg _
  have hq : 0≤q := by positivity
  have hIter (n : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) T) :
      ‖δ t‖≤ N*((q*t)^n/(n.factorial:ℝ)) := by
    induction n generalizing t with
    | zero => simpa using hN ht
    | succ n ih =>
      rw [hd t ht.1]
      unfold forwardMatrix
      calc
        _ ≤ ∫ s : ℝ in 0..t, ‖B s*δ (t-s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s : ℝ in 0..t, q*(N*((q*(t-s))^n/(n.factorial:ℝ))) := by
          rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
          apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((show Continuous (fun s : ℝ => q*(N*((q*(t-s))^n/(n.factorial:ℝ)))) by
              fun_prop).intervalIntegrable 0 t).1
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hs' : s∈Icc (0:ℝ) T := ⟨hs.1.le,hs.2.trans ht.2⟩
          have hu : t-s∈Icc (0:ℝ) T :=
            ⟨sub_nonneg.mpr hs.2,(sub_le_self _ hs.1.le).trans ht.2⟩
          calc
            _ ≤ (Fintype.card I:ℝ)*(‖B s‖*‖δ (t-s)‖) := mat_norm_mul_dim _ _
            _ ≤ (Fintype.card I:ℝ)*(M*(N*((q*(t-s))^n/(n.factorial:ℝ)))) := by
              gcongr
              exacts [hM hs',ih _ hu]
            _ = _ := by dsimp [q]; ring
        _ = _ := integral_iterateWeight q N t n
  have hL : Tendsto (fun n : ℕ => N*((q*T)^n/(n.factorial:ℝ))) atTop (𝓝 0) :=
    ((Real.summable_pow_div_factorial (q*T)).mul_left N).tendsto_atTop_zero
  have hev : ∀ᶠ n : ℕ in (atTop : Filter ℕ), ‖δ T‖≤N*((q*T)^n/(n.factorial:ℝ)) :=
    Eventually.of_forall fun n : ℕ => hIter n T ⟨hT,le_rfl⟩
  have ha : ‖δ T‖≤0 :=
    (isClosed_Ici (a := ‖δ T‖)).mem_of_tendsto hL hev
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ha (norm_nonneg _)))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
theorem observed_pole_preserving_integrated_convergence (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcontU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hcU : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (C : ℕ → ℝ → Mat) (M : ℕ → ℝ) (γ γ₀ b : ℝ)
    (hM : ∀ k,0≤M k) (hγ₀ : 0<γ₀) (hgap : γ₀<γ) (hb : γ₀<b)
    (hC0 : ∀ t i j, C 0 t i j=compressedEntry U J i j t)
    (hcont : ∀ k≤6,∀ i j,ContinuousOn (fun t => C k t i j) (Ici 0))
    (hd : ∀ k<6,∀ i j t,0<t → HasDerivAt (fun s => C k s i j) (C (k+1) t i j) t)
    (hdec : ∀ k≤6,∀ i j t,0<t → ‖C k t i j‖≤M k*Real.exp (-γ*t)) :
    ∃ (P : Finset ℂ) (η : ℝ) (R : P → ℂ → Mat) (Kf K : ℝ → Mat), 0<η ∧
      (∀ z,z∈P ↔ z.re=0 ∧ (actualG U J z).det=0) ∧
      (∀ p : P, (R p 0).PosSemidef ∧
        Set.range (R p 0).mulVec = {u | (actualG U J p.val).mulVec u=0}) ∧
      Continuous Kf ∧ Continuous K ∧
      (∀ t,K t = purePoleTerms P (fun p => R p 0) t+Kf t) ∧
      (∃ E₀≥0,∀ t>0,‖Kf t‖≤E₀*Real.exp ((-η/2)*t)) ∧
      (∀ z,0<z.re → vectorLaplace K z = (actualG U J z)⁻¹-z • (1:Mat)+C 1 0) ∧
      (C 0 0=1) ∧ (∀ t≥0,C 1 t=C 1 0*C 0 t-forwardMatrix K (C 0) t) ∧
      (∃ (a B T W q : ℝ),0<a ∧ 0≤B ∧ 0≤T ∧ 0≤W ∧ 0≤q ∧
        ∃ X : ℝ → ℝ → Mat, ∀ τ≥0,
          ContinuousOn (X τ) (Ici 0) ∧ X τ 0=1 ∧
          (∀ t≥0,‖X τ t‖≤W*Real.exp (q*t)) ∧
          (∀ t≥0,X τ t=C 0 t+forwardMatrix
            (forwardMatrix (C 0) (fun s => K s -
              (purePoleTerms P (fun p => R p 0) s + sharpCutoffKernel Kf τ s))) (X τ) t) ∧
          (∀ t≥0,X τ t=1+forwardMatrix (fun u => cutoffIntegratedKernel Kf (C 1 0) τ u -
            (∫ s in (0:ℝ)..u,purePoleTerms P (fun p => R p 0) s)) (X τ) t) ∧
          (∀ Y : ℝ → Mat, ContinuousOn Y (Ici 0) →
            (∀ t≥0,Y t=1+forwardMatrix (fun u => cutoffIntegratedKernel Kf (C 1 0) τ u -
              (∫ s in (0:ℝ)..u,purePoleTerms P (fun p => R p 0) s)) Y t) →
            ∀ t≥0,Y t=X τ t) ∧
          (∀ t∈Icc (0:ℝ) τ,X τ t=C 0 t) ∧
          (T≤τ → ∀ t≥0,‖X τ t-C 0 t‖≤B*Real.exp (-a*τ))) := by
  classical
  obtain ⟨P,η,R,Kf,K,hη,hP,hPSD,hKf,hK,hmode,⟨A,hA,hKb⟩,hSym,hC0',hCeq,
    a,B,T,W,q,ha,hB,hT,hW,hq,X,hX⟩ :=
    observed_pole_preserving_cutoff_convergence U J hcontU hcU hu h0 C M γ γ₀ b
      hM hγ₀ hgap hb hC0 hcont hd hdec
  have hc : ContinuousOn (C 0) (Ici 0) :=
    continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (hcont 0 (by decide) i))
  have hcb (t : ℝ) (ht : 0<t) : ‖C 0 t‖≤M 0*Real.exp (-γ*t) :=
    (Matrix.norm_le_iff (mul_nonneg (hM 0) (Real.exp_nonneg _))).mpr
      (fun i j => hdec 0 (by decide) i j t ht)
  let M_K := (∑ p : P,‖R p 0‖)+A
  have hMK : 0≤M_K := add_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hA
  have hkb (t : ℝ) (ht : 0<t) : ‖K t‖≤M_K := by
    have hMode : ‖purePoleTerms P (fun p => R p 0) t‖≤∑ p : P,‖R p 0‖ := by
      simpa [purePoleTerms,norm_smul,Complex.norm_exp,Complex.mul_re,
        show ∀ p : P,p.val.re=0 from fun p => ((hP p.val).mp p.property).1] using
        (norm_sum_le Finset.univ (fun p : P => Complex.exp (p.val*(t:ℂ)) • R p 0))
    rw [hmode]
    exact (norm_add_le _ _).trans
      (add_le_add hMode ((hKb t ht).trans
        ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) hA).trans_eq (mul_one _))))
  have hγ : 0<γ := hγ₀.trans hgap
  have hGL (z : ℂ) (hz : 0<z.re) : vectorLaplace (C 0) z=actualG U J z := by
    have hi := cutoff_weight_integrable
      ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hcb z (add_pos hγ hz)
    ext i j
    let F : Mat →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => I → ℂ) i)
    have hh := F.integral_comp_comm hi
    change (∫ t : ℝ in Ioi 0, F (cutoffWeight z (C 0) t)) =
      F (∫ t : ℝ in Ioi 0,cutoffWeight z (C 0) t) at hh
    change (∫ t : ℝ in Ioi 0, cutoffWeight z (C 0) t) i j =
      laplace (compressedEntry U J i j) z
    rw [show (∫ t : ℝ in Ioi 0,cutoffWeight z (C 0) t) i j =
      F (∫ t : ℝ in Ioi 0,cutoffWeight z (C 0) t) by rfl, ←hh]
    change laplace (fun t => C 0 t i j) z=laplace (compressedEntry U J i j) z
    simp_rw [hC0]
  refine ⟨P,η,R,Kf,K,hη,hP,hPSD,hKf,hK,hmode,⟨A,hA,hKb⟩,hSym,hC0',hCeq,
    a,B,T,W,q,ha,hB,hT,hW,hq,X,?_⟩
  intro τ hτ
  obtain ⟨hXc,hX0,hXb,hv,hpre,hrate⟩ := hX τ hτ
  suffices H : (∀ t≥0,X τ t=1+forwardMatrix (fun u => cutoffIntegratedKernel Kf (C 1 0) τ u -
        (∫ s in (0:ℝ)..u,purePoleTerms P (fun p => R p 0) s)) (X τ) t) ∧
      (∀ Y : ℝ → Mat, ContinuousOn Y (Ici 0) →
        (∀ t≥0,Y t=1+forwardMatrix (fun u => cutoffIntegratedKernel Kf (C 1 0) τ u -
          (∫ s in (0:ℝ)..u,purePoleTerms P (fun p => R p 0) s)) Y t) →
        ∀ t≥0,Y t=X τ t) from ⟨hXc,hX0,hXb,hv,H.1,H.2,hpre,hrate⟩
  let F := purePoleTerms P (fun p => R p 0)
  let E₀ := discardedKernel Kf τ
  let D := C 1 0
  let B₀ := fun t => cutoffIntegratedKernel Kf D τ t - ∫ s in (0:ℝ)..t,F s
  have hFdef (t : ℝ) : F t=K t-Kf t := by
    change purePoleTerms P (fun p => R p 0) t=_
    rw [hmode t]
    abel
  have hFc : Continuous F := (hK.sub hKf).congr fun t => (hFdef t).symm
  have hsplit (t : ℝ) : K t-E₀ t = F t+sharpCutoffKernel Kf τ t := by
    dsimp only [E₀,discardedKernel]
    rw [hFdef]
    abel
  have hBc : Continuous B₀ := by
    apply Continuous.sub
    · apply continuous_const.sub
      exact (intervalIntegral.continuous_primitive (fun x y => hKf.intervalIntegrable x y) 0).comp
        (continuous_id.min continuous_const)
    · exact intervalIntegral.continuous_primitive (fun x y => hFc.intervalIntegrable x y) 0
  have hBdef (t : ℝ) (ht : 0≤t) :
      B₀ t=D-forwardMatrix (fun s => K s-E₀ s) (fun _ => (1:Mat)) t := by
    dsimp only [B₀]
    rw [integrated_cutoff_eq Kf hKf D τ t hτ ht]
    unfold forwardMatrix
    simp_rw [mul_one,hsplit]
    have hi : IntervalIntegrable (sharpCutoffKernel Kf τ) volume 0 t := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
      exact ((hKf.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Iic)
    rw [intervalIntegral.integral_add (hFc.intervalIntegrable _ _) hi]
    abel
  have htailb (t : ℝ) (ht : 0<t) : ‖E₀ t‖≤A := by
    have hbound : ‖Kf t‖≤A := (hKb t ht).trans
      (mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr (by nlinarith)))
    dsimp only [E₀]
    rw [discarded_eq_indicator]
    by_cases hh : t∈Ioi τ
    · rwa [indicator_of_mem hh]
    · rw [indicator_of_notMem hh,norm_zero]
      exact hA
  have hxInt : ∀ t≥0,X τ t=1+forwardMatrix B₀ (X τ) t := by
    apply integrated_of_ordered_variation (C 0) (X τ) K E₀ D B₀ q hBc hBdef hXc
    · intro z hz
      have hp : 0<z.re := hq.trans_lt hz
      refine ⟨cutoff_weight_integrable
        ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hcb z
        (add_pos hγ hp),cutoff_weight_integrable
        ((hXc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) (γ := -q)
        (fun t ht => by simpa only [neg_neg] using hXb t ht.le) z (by linarith),
        cutoff_weight_integrable hK.aestronglyMeasurable (γ := 0) (fun t ht => by simpa using hkb t ht) z
        (by simpa),?_⟩
      apply cutoff_weight_integrable (γ := 0)
      · simpa only [E₀,discarded_eq_indicator] using
          ((hKf.aestronglyMeasurable.indicator (measurableSet_Ioi (a := τ))).restrict :
            AEStronglyMeasurable ((Ioi τ).indicator Kf) (volume.restrict (Ioi (0:ℝ))))
      · intro t ht
        simpa using htailb t ht
      · simpa
    · intro z hz
      rw [hGL z hz]
      exact hSym z hz
    · intro z hz
      rw [hGL z hz]
      exact actualG_right_invertible U J hcontU hcU hu h0 z hz
    · intro t ht
      have hef : (fun s => K s-(purePoleTerms P (fun p => R p 0) s + sharpCutoffKernel Kf τ s)) = E₀ := by
        funext s
        rw [←hsplit s]
        abel
      simpa only [hef] using hv t ht

  exact ⟨hxInt,fun Y hY heq => local_supremum_integrated hBc hY hXc heq hxInt⟩

#print axioms observed_pole_preserving_integrated_convergence
end MZResidue.Corrected
