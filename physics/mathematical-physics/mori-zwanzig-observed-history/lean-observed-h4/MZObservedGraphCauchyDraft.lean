import MZFeedbackLemma41Draft
open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem generatorGraph_primitive_on_horizon (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (X Y : ℝ → H) (hX : Continuous X) (hY : Continuous Y)
    (t : ℝ) (ht : 0≤t) (hg : ∀ s∈Icc 0 t, InGeneratorGraph U (X s) (Y s)) :
    InGeneratorGraph U (primitive X t) (primitive Y t) := by
  have hx : IntegrableOn X (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hX.intervalIntegrable 0 t)
  have hy : IntegrableOn Y (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hY.intervalIntegrable 0 t)
  have he := generatorGraph_integral U hU hc hu h0 X Y hx hy
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs=>hg _ (Ioc_subset_Icc_self hs))
  simpa only [primitive,intervalIntegral.integral_of_le ht] using he

omit [CompleteSpace H] in
theorem primitive_sub_cont (X Y : ℝ → H) (hx : Continuous X) (hy : Continuous Y) (t : ℝ) :
    primitive (X-Y) t=primitive X t-primitive Y t :=
  intervalIntegral.integral_sub (hx.intervalIntegrable _ _) (hy.intervalIntegrable _ _)

theorem observed_primitive_Cauchy_unique
    (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (a : H) (x : ℝ → H) (hx : Continuous x)
    (T : ℝ) (hT : 0<T)
    (hg : ∀ t∈Icc 0 T, InGeneratorGraph U (primitive x t) (x t-t • a)) :
    ∀ t∈Icc 0 T, x t=primitive (feedbackOrbit U a) t := by
  let X := primitive (feedbackOrbit U a)
  have hX : Continuous X := locallyIntegrable_continuous_primitive _ (feedbackOrbit_continuous U hU a).locallyIntegrable
  have hA (t : ℝ) (ht : 0≤t) : InGeneratorGraph U (primitive X t) (X t-t • a) := by
    have hgA := generatorGraph_primitive_on_horizon U hU hc hu h0 X (fun s=>feedbackOrbit U a s-a)
      hX ((feedbackOrbit_continuous U hU a).sub continuous_const) t ht (fun s hs=>by
        simpa [X,feedbackOrbit,max_eq_left hs.1] using feedback_semigroup_primitive_graph U hU hu h0 a s hs.1)
    have hp : primitive (fun s => feedbackOrbit U a s-a) t=X t-t • a := by
      unfold primitive X
      rw [intervalIntegral.integral_sub ((feedbackOrbit_continuous U hU a).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,sub_zero]
      rfl
    rwa [hp] at hgA
  let z := x-X
  let Z := primitive z
  have hz : Continuous z := hx.sub hX
  have hZG (t : ℝ) (ht : t∈Icc 0 T) : InGeneratorGraph U (Z t) (z t) := by
    have he := generatorGraph_sub_smul U (hg t ht) (hA t ht.1) (1:ℝ)
    rw [one_smul,one_smul] at he
    rw [show Z t = primitive x t-primitive X t from primitive_sub_cont x X hx hX t]
    convert he using 1
    change x t-X t=(x t-t • a)-(X t-t • a)
    abel
  letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  have hd (t : ℝ) : HasDerivAt Z (z t) t := continuous_primitive_deriv z hz t
  have hE (t : ℝ) : HasDerivAt (fun s=>‖Z s‖^2) (2*(inner ℂ (Z t) (z t)).re) t := by
    simpa only [real_inner_eq_re_inner ℂ] using (hd t).norm_sq
  have hAnti : AntitoneOn (fun s=>‖Z s‖^2) (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _=>(hE t).continuousAt.continuousWithinAt)
      (fun t _=>(hE t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hE t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (generatorGraph_dissipative U hc h0 (hZG t (interior_subset ht)))
  have hZ (t : ℝ) (ht : t∈Icc 0 T) : Z t=0 := by
    have he := hAnti (show (0:ℝ)∈Icc 0 T from ⟨le_rfl,hT.le⟩) ht ht.1
    have h0 : Z 0=0 := by simp [Z,primitive]
    change ‖Z t‖^2≤‖Z 0‖^2 at he
    rw [h0,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] at he
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Z t)])
  have hi (t : ℝ) (ht : t∈Ioo 0 T) : z t=0 := by
    have he : Z =ᶠ[𝓝 t] fun _ => (0:H) :=
      (show ∀ᶠ s in 𝓝 t, s∈Ioo 0 T from isOpen_Ioo.mem_nhds ht).mono (fun s hs => hZ s (Ioo_subset_Icc_self hs))
    rw [← (hd t).deriv,he.deriv_eq,deriv_const]
  have hclosed : IsClosed {s | z s=0} := isClosed_eq hz continuous_const
  have hsub := hclosed.closure_subset_iff.mpr (show Ioo (0:ℝ) T ⊆ {s | z s=0} from hi)
  rw [closure_Ioo hT.ne] at hsub
  exact fun t ht => sub_eq_zero.mp (hsub ht)

#print axioms observed_primitive_Cauchy_unique
end MZResidue
