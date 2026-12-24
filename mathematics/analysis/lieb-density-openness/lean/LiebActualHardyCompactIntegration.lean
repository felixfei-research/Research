import LiebActualHardyVectorField

/-! Genuine compact Cartesian integration by parts with the actual
regularized Hardy field. A smooth compact plateau test equals one
on the supports of the differentiated compact product, so the
integral of its coordinate derivative is zero. -/
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace BigOperators ContDiff
namespace LiebFiniteSpinSewing
variable {N d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_compact_cartesian_derivative_integral_zero (i:I) (a b:X→ℝ)
    (ha:Continuous a) (hb:Continuous b) (hA:HasCompactSupport a) (hB:HasCompactSupport b)
    (hD:∀ Y z t,HasDerivAt (fun s=>a (i.1.insertNth (i.2.insertNth s z) Y)) (b (i.1.insertNth (i.2.insertNth t z) Y)) t) :
    (∫ x,b x)=0 := by
  obtain ⟨r,hr⟩:=((hA.isCompact.union hB.isCompact).isBounded).subset_ball (0:X)
  let L:=max r 1
  have hL:0<L:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsub:tsupport a∪tsupport b⊆ball (0:X) L := hr.trans (ball_subset_ball (le_max_left _ _))
  let φ:ContDiffBump (0:X):=⟨L,2*L,hL,by linarith⟩
  let ψ (x:X):ℝ:=fderiv ℝ (φ:X→ℝ) x (actualParticleCoordinateDirection i.1 i.2)
  have hφ:∀ x∈ball (0:X) L,φ x=1 := fun x hx=>φ.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hψ:∀ x∈ball (0:X) L,ψ x=0 := by
    intro x hx
    have he:(φ:X→ℝ)=ᶠ[𝓝 x] (fun _=>1) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hx) hφ
    have hder : fderiv ℝ (φ:X→ℝ) x=0 := he.fderiv_eq.trans (by simp)
    unfold ψ
    rw [hder]
    rfl
  have hSmooth:ContDiff ℝ ∞ (φ:X→ℝ) := φ.contDiff
  have hW:=actual_compact_C1_configuration_coordinate_weak i.1 i.2 a b φ ψ ha hb hSmooth.continuous
    (hSmooth.continuous_fderiv_apply (by simp) |>.comp (continuous_id.prodMk continuous_const))
    hA hB φ.hasCompactSupport (φ.hasCompactSupport.fderiv_apply ℝ _)
    hD (fun Y z t=>(hSmooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (actual_particle_coordinate_path_derivative i.1 i.2 Y z t))
  have he1:(fun x=>ψ x*a x)=(0:X→ℝ) := by
    funext x
    by_cases hx:x∈ball (0:X) L
    · simp [hψ x hx]
    · have h0:a x=0 := by
        by_contra h
        exact hx (hsub (Or.inl (subset_closure h)))
      simp [h0]
  have he2:(fun x=>φ x*b x)=b := by
    funext x
    by_cases hx:x∈ball (0:X) L
    · simp [hφ x hx]
    · have h0:b x=0 := by
        by_contra h
        exact hx (hsub (Or.inr (subset_closure h)))
      simp [h0]
  rw [show (∫ x,ψ x*a x)=∫ x,(0:X→ℝ) x from congrArg (fun f:X→ℝ=>∫ x,f x) he1,
    show (∫ x,φ x*b x)=∫ x,b x from congrArg (fun f:X→ℝ=>∫ x,f x) he2
    ] at hW
  simpa using hW

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem actual_hardy_compact_field_product_integral_zero
    (ε:ℝ) (hε:0<ε) (i:I) (v:X→H) (w:I→X→H)
    (hv:Continuous v) (hw:∀ j,Continuous (w j))
    (hV:HasCompactSupport v) (hW:∀ j,HasCompactSupport (w j))
    (hD:∀ j Y z t,HasDerivAt (fun s=>v (j.1.insertNth (j.2.insertNth s z) Y))
      (w j (j.1.insertNth (j.2.insertNth t z) Y)) t) :
    (∫ x,actualHardyFieldJet ε i x*‖v x‖^2+2*actualHardyField ε i x*inner ℝ (v x) (w i x))=0 := by
  let a (x:X):ℝ := actualHardyField ε i x*‖v x‖^2
  let b (x:X):ℝ := actualHardyFieldJet ε i x*‖v x‖^2+
    2*actualHardyField ε i x*inner ℝ (v x) (w i x)
  have hA:HasCompactSupport a := (hV.norm.comp_left (g:=fun t:ℝ=>t^2) (by simp)).mul_left
  have hB1:HasCompactSupport (fun x=>actualHardyFieldJet ε i x*‖v x‖^2) :=
    (hV.norm.comp_left (g:=fun t:ℝ=>t^2) (by simp)).mul_left
  have hInner:HasCompactSupport (fun x=>inner ℝ (v x) (w i x)) := by
    apply HasCompactSupport.intro hV.isCompact
    intro x hx
    have h0:v x=0 := by by_contra h; exact hx (subset_closure h)
    rw [h0,inner_zero_left]
  have hB2:HasCompactSupport (fun x=>2*actualHardyField ε i x*inner ℝ (v x) (w i x)) := hInner.mul_left
  have hAc:Continuous a := (actual_hardy_field_smooth ε hε i).continuous.mul (hv.norm.pow 2)
  have hBc:Continuous b := ((actual_hardy_field_jet_continuous ε hε i).mul (hv.norm.pow 2)).add
    ((continuous_const.mul (actual_hardy_field_smooth ε hε i).continuous).mul (hv.inner (hw i)))
  apply actual_compact_cartesian_derivative_integral_zero i a b hAc hBc hA (hB1.add hB2)
  intro Y z t
  have hJ:=(actual_hardy_field_line_jet ε hε i Y z t).mul ((hD i Y z t).norm_sq)
  convert hJ using 1 <;> unfold b <;> ring

#print axioms actual_compact_cartesian_derivative_integral_zero
#print axioms actual_hardy_compact_field_product_integral_zero
end LiebFiniteSpinSewing
