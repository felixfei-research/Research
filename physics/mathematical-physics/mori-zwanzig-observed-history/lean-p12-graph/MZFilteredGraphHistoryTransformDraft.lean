import MZFilteredGraphTransferAlgebraDraft

open MeasureTheory Set Matrix
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L¹₊" => Ioi (0:ℝ)

theorem weightedLaplace_clm
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (T : A →L[ℂ] B) (z : ℂ) (f : ℝ → A) (h : IntegrableOn (weightLaplace z f) L¹₊) :
    IntegrableOn (weightLaplace z (fun t => T (f t))) L¹₊ ∧
      vectorLaplace (fun t => T (f t)) z = T (vectorLaplace f z) := by
  have he : T ∘ weightLaplace z f = weightLaplace z (fun t => T (f t)) := by
    funext t
    simp only [weightLaplace, Function.comp_apply,map_smul]
  constructor
  · rw [← he]
    exact T.integrable_comp h
  · change (∫ t in L¹₊, weightLaplace z (fun t => T (f t)) t) = _
    rw [← he]
    exact T.integral_comp_comm h

theorem generatorGraph_scalar (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) {x y : H} (c : ℂ) (h : InGeneratorGraph U x y) :
    InGeneratorGraph U (c • x) (c • y) := by
  let R := actualResolventCLM U hU hc 1 (by norm_num)
  have hp (v w : H) : InGeneratorGraph U v w ↔ v=R (v-w) := by
    simpa only [R,one_smul] using generatorGraph_iff_resolvent U hU hc hu h0 1 (by norm_num) v w
  apply (hp _ _).mpr
  rw [← smul_sub,map_smul,← (hp x y).mp h]

set_option maxHeartbeats 1000000 in
/-- The Laplace transform of any original zero-initial integrated generator-graph
solution (H.1), with the legitimate exponential integrability, is the actual
filtered symbol (H.9). The graph solution itself is not an assumed spectral formula. -/
theorem actual_integrated_graph_history_transform
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ : ℝ) (hρ : 0<ρ) (z : ℂ) (hz : 0<z.re)
    (q : ℝ → H) (r f : ℝ → E)
    (hq : IntegrableOn (weightLaplace z q) L¹₊)
    (hr : IntegrableOn (weightLaplace z r) L¹₊)
    (hf : IntegrableOn (weightLaplace z f) L¹₊)
    (horth : ∀ᵐ t ∂volume.restrict L¹₊, J.toContinuousLinearMap.adjoint (q t)=0)
    (hgraph : ∀ᵐ t ∂volume.restrict L¹₊,
      InGeneratorGraph U (primitive (fun s => q s+J (r s)) t)
        (q t+J ((ρ:ℂ) • primitive r t-primitive f t))) :
    vectorLaplace r z =
      (filteredMatrix (actualG U J z) z ρ).toEuclideanLin (vectorLaplace f z) := by
  let j : E →L[ℂ] H := J.toContinuousLinearMap
  let p : H →L[ℂ] E := j.adjoint
  let Q := vectorLaplace q z
  let R := vectorLaplace r z
  let F := vectorLaplace f z
  let X := primitive (fun t => q t+j (r t))
  let Y := fun t => q t+j ((ρ:ℂ) • primitive r t-primitive f t)
  have hwa : weightLaplace z (fun t => q t+j (r t)) =
      weightLaplace z q + weightLaplace z (fun t => j (r t)) := by
    funext t; simp [weightLaplace,smul_add]
  have hwi : IntegrableOn (weightLaplace z (fun t => q t+j (r t))) L¹₊ := by
    rw [hwa]
    exact hq.add (weightedLaplace_clm j z r hr).1
  have hwl : vectorLaplace (fun t => q t+j (r t)) z=Q+j R := by
    change (∫ t in L¹₊, weightLaplace z (fun t => q t+j (r t)) t) = _
    rw [hwa]
    simp only [Pi.add_apply]
    rw [integral_add hq (weightedLaplace_clm j z r hr).1]
    exact congrArg (Q + ·) (weightedLaplace_clm j z r hr).2
  obtain ⟨hXi,hX⟩ := primitive_laplace z hz (fun t => q t+j (r t)) hwi
  rw [hwl] at hX
  obtain ⟨hri,hrl⟩ := primitive_laplace z hz r hr
  obtain ⟨hfi,hfl⟩ := primitive_laplace z hz f hf
  let k := fun t => (ρ:ℂ) • primitive r t-primitive f t
  have hka : weightLaplace z k =
      (ρ:ℂ) • weightLaplace z (primitive r) - weightLaplace z (primitive f) := by
    funext t
    change Complex.exp (-z*(t:ℂ)) • ((ρ:ℂ) • primitive r t-primitive f t) = _
    rw [smul_sub,smul_comm (Complex.exp _) (ρ:ℂ)]
    rfl
  have hk : IntegrableOn (weightLaplace z k) L¹₊ := by
    rw [hka]
    exact (hri.smul (ρ:ℂ)).sub hfi
  have hkl : vectorLaplace k z = (ρ:ℂ) • (z⁻¹ • R) - z⁻¹ • F := by
    change (∫ t in L¹₊, weightLaplace z k t) = _
    rw [hka]
    change (∫ t in L¹₊, ((ρ:ℂ) • weightLaplace z (primitive r)) t - weightLaplace z (primitive f) t) = _
    rw [integral_sub (hri.smul (ρ:ℂ)) hfi]
    simp only [Pi.smul_apply, integral_smul]
    exact congrArg₂ (· - ·) (congrArg ((ρ:ℂ) • ·) hrl) hfl
  have hya : weightLaplace z Y = weightLaplace z q + weightLaplace z (fun t => j (k t)) := by
    funext t; simp [Y,k,weightLaplace,smul_add]
  have hYi : IntegrableOn (weightLaplace z Y) L¹₊ := by
    rw [hya]
    exact hq.add (weightedLaplace_clm j z k hk).1
  have hY : vectorLaplace Y z=Q+j ((ρ:ℂ) • (z⁻¹ • R)-z⁻¹ • F) := by
    change (∫ t in L¹₊, weightLaplace z Y t) = _
    rw [hya]
    simp only [Pi.add_apply]
    rw [integral_add hq (weightedLaplace_clm j z k hk).1]
    exact congrArg (Q + ·) ((weightedLaplace_clm j z k hk).2.trans (congrArg j hkl))
  have hXY : InGeneratorGraph U (vectorLaplace X z) (vectorLaplace Y z) := by
    apply generatorGraph_integral U hU hc hu h0 (weightLaplace z X) (weightLaplace z Y) hXi hYi
    filter_upwards [hgraph] with t ht
    exact generatorGraph_scalar U hU hc hu h0 _ ht
  have hz0 : z≠0 := fun he => by simp [he] at hz
  have hx : z • vectorLaplace X z=Q+j R := by
    rw [hX,smul_smul,mul_inv_cancel₀ hz0,one_smul]
  have hy : z • vectorLaplace Y z=z • Q+j ((ρ:ℂ) • R-F) := by
    rw [hY,smul_add,← map_smul,smul_sub]
    have hzc (x : E) : z • (z⁻¹ • x)=x := by rw [smul_smul,mul_inv_cancel₀ hz0,one_smul]
    rw [smul_comm z (ρ:ℂ),hzc,hzc]

  have hh := generatorGraph_scalar U hU hc hu h0 z hXY
  rw [hx,hy] at hh
  have hres := actual_laplace_recovers_generator_pair U hU hc hu h0 z hz hh
  have hdrive : z • (Q+j R)-(z • Q+j ((ρ:ℂ) • R-F)) = j (F+(z-(ρ:ℂ)) • R) := by
    rw [smul_add,← map_smul]
    rw [show z • Q+j (z • R)-(z • Q+j ((ρ:ℂ) • R-F))=j (z • R)-j ((ρ:ℂ) • R-F) by abel]
    rw [← map_sub,sub_smul]
    congr 1
    abel
  rw [hdrive] at hres
  have hpQ : p Q=0 := by
    rw [← (weightedLaplace_clm p z q hq).2]
    unfold vectorLaplace
    calc
      _ = ∫ _ : ℝ in L¹₊, (0:E) := by
        apply integral_congr_ae
        filter_upwards [horth] with t ht
        change Complex.exp (-z*(t:ℂ)) • p (q t)=_
        rw [ht,smul_zero]
      _ = _ := integral_zero _ _
  have hpJ (v : E) : p (j v)=v := by
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact J.inner_map_map _ _
  have hcomp (v : E) : p (semigroupLaplace U z (j v))=(actualG U J z).toEuclideanLin v := by
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right, actualG_action_pair U J hU hc z hz]
    rfl
  have hR : R=(actualG U J z).toEuclideanLin (F+(z-(ρ:ℂ)) • R) := by
    have hp := congrArg p hres
    rw [hcomp] at hp
    rw [show p (Q+j R)=p Q+p (j R) from p.map_add _ _, hpQ,hpJ,zero_add] at hp
    exact hp.symm
  exact filtered_of_line_equation _ z ρ hρ
    (actualG_right_invertible U J hU hc hu h0 z hz)
    (actualG_strong_real U J hU hc hu h0 z hz) F R hR

#print axioms actual_integrated_graph_history_transform
end MZResidue
