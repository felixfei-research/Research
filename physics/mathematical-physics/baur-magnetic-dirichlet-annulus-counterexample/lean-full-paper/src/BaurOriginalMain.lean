import BaurOriginalRadiusTheorem
import BaurEigenMultiplicity
import BaurCompactResolvent
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace BaurAnnulus
set_option maxHeartbeats 2400000

section generic
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

/-- Counted eigenvalues: the displayed independent prefix consists of actual
operator eigenvectors, with increasing eigenvalues; all eigenvectors of strictly
smaller eigenvalue lie in the span of the previous k physical eigenvectors. -/
def BaurOrderedPhysicalCertificate (A:BaurActualFormData E F) (k:ℕ) (rate:ℝ):Prop :=
  ∃ v:Fin (k+1)→F,∃ value:Fin (k+1)→ℝ,
    LinearIndependent ℂ v ∧ Monotone value ∧ value (Fin.last k)=rate ∧
    (∀ i,baurFriedrichsGraph A (v i) ((value i:ℂ)•v i)) ∧
    ∀ x:F,∀ t:ℝ,x≠0 → t < rate → baurFriedrichsGraph A x ((t:ℂ)•x)→
      x∈Submodule.span ℂ (range (fun i:Fin k=>v i.castSucc))

theorem baur_ordered_physical_certificate {A:BaurActualFormData E F} {k:ℕ} (P:BaurEigenPrefix A.J (k+1)):
    BaurOrderedPhysicalCertificate A k (baurMinmaxRate A.J (k+1)) := by
  let v:=fun i:Fin (k+1)=>A.J (P.v i)
  let r:=fun i:Fin (k+1)=>1/P.μ i-1
  have hI:LinearIndependent ℂ v:=P.orthonormal.linearIndependent.map' A.J.toLinearMap
    (LinearMap.ker_eq_bot.mpr A.injective)
  have hm:Monotone r:=by
    intro i j hij
    exact sub_le_sub_right (one_div_le_one_div_of_le (P.pos j) (baur_eigen_prefix_antitone P hij)) _
  have hEq:=baur_prefix_minmax P
  refine ⟨v,r,hI,hm,hEq.symm,fun i=>(baur_eigen_prefix_physical P i).2,?_⟩
  intro x t hx ht h
  rw [hEq] at ht
  exact baur_physical_prefix_covers_smaller P hx ht h
end generic

/-- Actual physical magnetic Dirichlet Friedrichs operator, with compact
resolvent and counted variational eigenvalues in every bounded nonempty open
domain. All graphs are formed from the smooth compact physical core. -/
theorem baur_physical_dirichlet_spectral (B:ℝ) {Ω:Set ℂ} (hΩ:IsOpen Ω) (hne:Ω.Nonempty)
    {R:ℝ} (hR:0<R) (hBound:∀ z∈Ω,‖z‖<R) (k:ℕ):
    let A:=baurPhysicalFormData B hΩ
    IsCompact (closure (baurGenericResolvent (E:=baurFormSpace B Ω) (F:=baurPhysicalState Ω) A.J '' Metric.closedBall (0:baurPhysicalState Ω) 1)) ∧
    BaurOrderedPhysicalCertificate (E:=baurFormSpace B Ω) (F:=baurPhysicalState Ω) A k (baurPhysicalEigenvalue B hΩ (k+1)) := by
  let A:=baurPhysicalFormData B hΩ
  have hc:BaurSequentialCompactLinear (E:=baurFormSpace B Ω) (F:=baurPhysicalState Ω) A.J:=
    baur_physical_form_seqcompact B hΩ hR hBound
  obtain ⟨P⟩:=baur_physical_eigen_prefix B hΩ hne hR hBound (k+1)
  let P':BaurEigenPrefix (E:=baurFormSpace B Ω) (F:=baurPhysicalState Ω) A.J (k+1):=P
  exact ⟨baur_form_resolvent_compact (E:=baurFormSpace B Ω) (F:=baurPhysicalState Ω) A hc,
    baur_ordered_physical_certificate (E:=baurFormSpace B Ω) (F:=baurPhysicalState Ω) (A:=A) P'⟩

/-- The literal area-one annulus and disk are the domains of these actual
counted spectral values. The full original theorem is independent of any
assumed radial eigenbranch or min–max comparison. -/
theorem baur_original_disk_annulus_spectral (B:ℝ) (ε:ℝ) (hε:0<ε) (k:ℕ):
    (let A:=baurPhysicalFormData B (Ω:=baurOriginalDisk) isOpen_ball
     BaurOrderedPhysicalCertificate (E:=baurFormSpace B baurOriginalDisk) (F:=baurPhysicalState baurOriginalDisk)
       A k (baurPhysicalEigenvalue B (Ω:=baurOriginalDisk) isOpen_ball (k+1))) ∧
    (let A:=baurPhysicalFormData B (Ω:=baurOriginalAnnulus ε) (isOpen_Ioo.preimage continuous_norm)
     BaurOrderedPhysicalCertificate (E:=baurFormSpace B (baurOriginalAnnulus ε)) (F:=baurPhysicalState (baurOriginalAnnulus ε))
       A k (baurPhysicalEigenvalue B (Ω:=baurOriginalAnnulus ε) (isOpen_Ioo.preimage continuous_norm) (k+1))) := by
  have hD:baurOriginalDisk.Nonempty:=⟨0,by simp [baurOriginalDisk,baur_unit_disk_radius_pos]⟩
  have hDB:∀ z∈baurOriginalDisk,‖z‖<baurUnitDiskRadius:=by intro z hz;simpa [baurOriginalDisk,Metric.mem_ball,dist_zero_right] using hz
  have hR:ε<Real.sqrt (baurUnitDiskRadius^2+ε^2):=by
    calc
      ε=Real.sqrt (ε^2):=(Real.sqrt_sq hε.le).symm
      _<Real.sqrt (baurUnitDiskRadius^2+ε^2):=Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_pos_of_pos baur_unit_disk_radius_pos])
  have hA:∀ z∈baurOriginalAnnulus ε,‖z‖<Real.sqrt (baurUnitDiskRadius^2+ε^2):=fun z hz=>hz.2
  exact ⟨(baur_physical_dirichlet_spectral B isOpen_ball hD baur_unit_disk_radius_pos hDB k).2,
    (baur_physical_dirichlet_spectral B (isOpen_Ioo.preimage continuous_norm) (baur_annulus_nonempty hε hR)
      (hε.trans hR) hA k).2⟩

#print axioms baur_ordered_physical_certificate
#print axioms baur_physical_dirichlet_spectral
#print axioms baur_original_disk_annulus_spectral
#print axioms baur_original_small_hole
#print axioms baur_original_explicit_hole
end BaurAnnulus
