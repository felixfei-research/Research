import OseenActualCartesianLinearAlgebra
open Real Set Filter
noncomputable section
namespace OseenRecovery

def Jcart (T γ l0 l r r0 N:ℝ) (y:Vec3) : Fin 3→Fin 3→ℝ :=
  linearMatrix (fderiv ℝ (cartField T γ l0 l r r0 N) y)
def divcart (J:Fin 3→Fin 3→ℝ) := J 0 0+J 1 1+J 2 2

theorem chartDirectionalRelations (T γ l0 l r r0 N:ℝ) (x:Vec3)
    (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N)
    (hx:x∈regularChart T γ l0 l r r0) :
    let p := physicalParams T γ l0 l r r0 N (x 0) (x 1)
    let R := Real.exp (-(x 0))
    let L := fderiv ℝ (cartField T γ l0 l r r0 N) (chartMap x)
    L (R • eR (x 1) (x 2))=dr (x 1) (x 2) (At p N⁻¹) (Bt p N⁻¹) (Ct p N⁻¹) ∧
    L (R • eθ (x 1) (x 2))=dθ (x 1) (x 2) (A p N⁻¹) (B p N⁻¹) (C p N⁻¹) (AθRaw p N) (Bθ p N⁻¹) (CθRaw p N) ∧
    L (R • eφ (x 2))=dφ (x 1) (x 2) (A p N⁻¹) (B p N⁻¹) (C p N⁻¹) := by
  obtain ⟨hd,h32,htT,htγ,h0,hl,hr,h4⟩:=hx
  let t:=x 0
  let θ:=x 1
  let φ:=x 2
  let p:=physicalParams T γ l0 l r r0 N t θ
  let R:=Real.exp (-t)
  let L:=fderiv ℝ (cartField T γ l0 l r r0 N) (chartMap x)
  have hdF : HasFDerivAt (cartField T γ l0 l r r0 N) L (chartMap x) :=
    (cartField_differentiableAt_chart T γ l0 l r r0 N x hT hγ h1 h2 h3 hN ⟨hd,h32,htT,htγ,h0,hl,hr,h4⟩).hasFDerivAt
  have htimeChart : HasDerivAt (fun s=>chart s θ φ) ((-R) • eR θ φ) t :=
    hasDerivAt_pi.mpr (fun i=>chartTimeDerivative t θ φ i)
  have htimePhys : HasDerivAt (fun s=>physicalField T γ l0 l r r0 N s θ φ)
      (frameComb θ φ (At p N⁻¹) (Bt p N⁻¹) (Ct p N⁻¹)) t :=
    hasDerivAt_pi.mpr (fun i=>actualPhysicalTimeDerivative T γ l0 l r r0 N t θ φ i hT hγ h1 h2 h3 hN hd.1 h32 htT htγ)
  have htEq : (fun s=>physicalField T γ l0 l r r0 N s θ φ) =ᶠ[nhds t] (cartField T γ l0 l r r0 N ∘ fun s=>chart s θ φ) := by
    filter_upwards [Ioi_mem_nhds hd.1] with s hs
    have h : (![s,θ,φ]:Vec3)∈chartDomain := by exact ⟨hs,hd.2.1,hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2⟩
    exact (cartFieldChart T γ l0 l r r0 N _ h).symm
  have htDer := (hdF.comp_hasDerivAt t htimeChart)
  have ht' := (htDer.congr_of_eventuallyEq htEq).unique htimePhys
  have hpChart : HasDerivAt (fun s=>chart t s φ) (R • eθ θ φ) θ :=
    hasDerivAt_pi.mpr (fun i=>chartPolarDerivative t θ φ i)
  have hpPhys : HasDerivAt (fun s=>physicalField T γ l0 l r r0 N t s φ)
      (frameComb θ φ (AθRaw p N-B p N⁻¹) (Bθ p N⁻¹+A p N⁻¹) (CθRaw p N)) θ :=
    hasDerivAt_pi.mpr (fun i=>actualPhysicalPolarDerivative T γ l0 l r r0 N t θ φ i hT hγ h1 h2 h3 hN hd.1 h0 hl hr h4)
  have hpEq : (fun s=>physicalField T γ l0 l r r0 N t s φ) =ᶠ[nhds θ] (cartField T γ l0 l r r0 N ∘ fun s=>chart t s φ) := by
    filter_upwards [Ioo_mem_nhds hd.2.1 hd.2.2.1] with s hs
    have h : (![t,s,φ]:Vec3)∈chartDomain := by exact ⟨hd.1,hs.1,hs.2,hd.2.2.2.1,hd.2.2.2.2⟩
    exact (cartFieldChart T γ l0 l r r0 N _ h).symm
  have hpDer := hdF.comp_hasDerivAt θ hpChart
  have hp' := (hpDer.congr_of_eventuallyEq hpEq).unique hpPhys
  have hfChart : HasDerivAt (fun s=>chart t θ s) ((R*Real.sin θ) • eφ φ) φ :=
    hasDerivAt_pi.mpr (fun i=>chartAzimuthDerivative t θ φ i)
  have hfPhys : HasDerivAt (fun s=>physicalField T γ l0 l r r0 N t θ s)
      (frameComb θ φ (-C p N⁻¹*Real.sin θ) (-C p N⁻¹*Real.cos θ) (A p N⁻¹*Real.sin θ+B p N⁻¹*Real.cos θ)) φ :=
    hasDerivAt_pi.mpr (fun i=>actualPhysicalAzimuthDerivative T γ l0 l r r0 N t θ φ i)
  have hfEq : (fun s=>physicalField T γ l0 l r r0 N t θ s) =ᶠ[nhds φ] (cartField T γ l0 l r r0 N ∘ fun s=>chart t θ s) := by
    filter_upwards [Ioo_mem_nhds hd.2.2.2.1 hd.2.2.2.2] with s hs
    have h : (![t,θ,s]:Vec3)∈chartDomain := by exact ⟨hd.1,hd.2.1,hd.2.2.1,hs.1,hs.2⟩
    exact (cartFieldChart T γ l0 l r r0 N _ h).symm
  have hfDer := hdF.comp_hasDerivAt φ hfChart
  have hf' := (hfDer.congr_of_eventuallyEq hfEq).unique hfPhys
  change L (R • eR θ φ)=_ ∧ L (R • eθ θ φ)=_ ∧ L (R • eφ φ)=_
  refine ⟨?_,hp',?_⟩
  · have he : L ((-R) • eR θ φ)=-(L (R • eR θ φ)) := by rw [neg_smul,map_neg]
    rw [he] at ht'
    rw [←neg_neg (L (R • eR θ φ)),ht']
    funext i; simp [dr,frameComb]; ring
  · have hs : Real.sin θ≠0 := (Real.sin_pos_of_pos_of_lt_pi hd.2.1 hd.2.2.1).ne'
    have he : L ((R*Real.sin θ) • eφ φ)=Real.sin θ • L (R • eφ φ) := by rw [mul_comm,mul_smul,map_smul]
    rw [he] at hf'
    funext i
    change L (R • eφ φ) i = dφ θ φ (A p N⁻¹) (B p N⁻¹) (C p N⁻¹) i
    have hh := congrFun hf' i
    simp only [Pi.smul_apply,smul_eq_mul] at hh
    apply (mul_left_cancel₀ hs)
    rw [hh]
    unfold dφ frameComb
    field_simp [hs]
    <;> ring

theorem chartFieldUnitEventually (T γ l0 l r r0 N:ℝ) (x:Vec3)
    (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N) (hx:x∈chartDomain) :
    ∀ᶠ y in nhds (chartMap x),vdot (cartField T γ l0 l r r0 N y) (cartField T γ l0 l r r0 N y)=1 := by
  let e:=chartEquiv x hx
  have hcd : HasStrictFDerivAt chartMap (e:Vec3→L[ℝ]Vec3) x := chart_contDiff.contDiffAt.hasStrictFDerivAt' (chart_hasFDerivAt x) le_rfl
  let inv:=HasStrictFDerivAt.localInverse chartMap e x hcd
  have hi : inv (chartMap x)=x := hcd.localInverse_apply_image
  have hloc : ∀ᶠ z in nhds (chartMap x),inv z∈chartDomain := by
    apply hcd.localInverse_continuousAt
    change chartDomain ∈ nhds (inv (chartMap x))
    rw [hi]; exact chartDomain_open.mem_nhds hx
  filter_upwards [hloc,hcd.eventually_right_inverse] with y hy he
  have he' : chartMap (inv y)=y := he
  have h:=cartFieldChart T γ l0 l r r0 N (inv y) hy
  rw [he'] at h
  rw [h]
  exact physicalField_unit T γ l0 l r r0 N _ _ _ hT hγ h1 h2 h3 hN

theorem unitPathDerivativeEventually {u : ℝ→Vec3} {t:ℝ} {v:Vec3}
    (h : HasDerivAt u v t) (hunit : ∀ᶠ x in nhds t,vdot (u x) (u x)=1) :
    vdot (u t) v=0 := by
  have hd0 := hasDerivAt_pi.mp h 0
  have hd1 := hasDerivAt_pi.mp h 1
  have hd2 := hasDerivAt_pi.mp h 2
  have hd := (((hd0.mul hd0).add (hd1.mul hd1)).add (hd2.mul hd2))
  change HasDerivAt (fun x=>vdot (u x) (u x)) _ t at hd
  have he : (fun _ : ℝ=>1) =ᶠ[nhds t] (fun x=>vdot (u x) (u x)) := by
    filter_upwards [hunit] with x hx; exact hx.symm
  have hz := (hd.congr_of_eventuallyEq he).unique (hasDerivAt_const t (1:ℝ))
  unfold vdot; linarith only [hz]

theorem cartUnitDerivative (T γ l0 l r r0 N:ℝ) (x:Vec3)
    (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N)
    (hx:x∈regularChart T γ l0 l r r0) (j:Fin 3) :
    vdot (cartField T γ l0 l r r0 N (chartMap x))
      (fun i=>Jcart T γ l0 l r r0 N (chartMap x) i j)=0 := by
  let y:=chartMap x
  let v : Vec3:=Pi.single j 1
  let path:=fun s:ℝ=>y+s • v
  have hpath : HasDerivAt path v 0 := by
    convert (hasDerivAt_const (0:ℝ) y).add ((hasDerivAt_id 0).smul_const v) using 1
    simp
  have hp0 : path 0=y := by simp [path]
  have hdF := (cartField_differentiableAt_chart T γ l0 l r r0 N x hT hγ h1 h2 h3 hN hx).hasFDerivAt
  have hd := hdF.comp_hasDerivAt_of_eq 0 hpath hp0.symm
  have hunit0 := chartFieldUnitEventually T γ l0 l r r0 N x hT hγ h1 h2 h3 hN hx.1
  have hu : ∀ᶠ s in nhds (0:ℝ),vdot (cartField T γ l0 l r r0 N (path s)) (cartField T γ l0 l r r0 N (path s))=1 := by
    have hcont : Tendsto path (nhds 0) (nhds y) := by
      have hh := hpath.continuousAt
      rwa [ContinuousAt,hp0] at hh
    exact hcont.eventually hunit0
  have h := unitPathDerivativeEventually hd hu
  change vdot (cartField T γ l0 l r r0 N (path 0)) (fderiv ℝ (cartField T γ l0 l r r0 N) y v)=0 at h
  rw [hp0] at h
  exact h

#print axioms chartDirectionalRelations
#print axioms cartUnitDerivative
end OseenRecovery
