import NashFiniteConditionalTails
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def distanceVariance (α : ℝ) (j : ℕ) : ℝ := 4*((j:ℝ)+1)^(-α)

lemma distanceVariance_nonneg (α : ℝ) (j : ℕ) : 0 ≤ distanceVariance α j := by
  unfold distanceVariance; positivity

lemma distanceVariance_summable {α : ℝ} (ha : 1<α) : Summable (distanceVariance α) := by
  have H := Real.summable_nat_rpow.mpr (show -α < -1 by linarith)
  have H' := (summable_nat_add_iff 1).mpr H
  unfold distanceVariance
  simpa [Nat.cast_add] using H'.mul_left (4:ℝ)

def distanceVarianceTail (α : ℝ) (R : ℕ) : ℝ :=
  (∑' j,distanceVariance α j) - ∑ j ∈ Finset.range R,distanceVariance α j

lemma distanceVarianceTail_tendsto {α : ℝ} (ha : 1<α) :
    Tendsto (distanceVarianceTail α) atTop (𝓝 0) := by
  have H := (distanceVariance_summable ha).hasSum.tendsto_sum_nat
  simpa [distanceVarianceTail] using (tendsto_const_nhds (x:=(∑' j,distanceVariance α j))).sub H

lemma distanceVarianceTail_bounds {α : ℝ} (ha : 1<α) (R : ℕ) (S : Finset ℕ)
    (hS : ∀ j∈S,R ≤ j) : ∑ j ∈ S,distanceVariance α j  ≤  distanceVarianceTail α R := by
  have hDis : Disjoint (Finset.range R) S := Finset.disjoint_left.mpr fun j hR hS' =>
    (not_lt_of_ge (hS j hS')) (Finset.mem_range.mp hR)
  have H := (distanceVariance_summable ha).sum_le_tsum (Finset.range R ∪ S)
    (fun j _=>distanceVariance_nonneg α j)
  rw [Finset.sum_union hDis] at H
  unfold distanceVarianceTail
  linarith

def incidentRadius {n : ℕ} (e : LocalEdge n) : ℕ := e.val.2.val-e.val.1.val-1

lemma incident_variance_exact {n : ℕ} (α : ℝ) (e : LocalEdge n) :
    (physicalVariance α e:ℝ)=distanceVariance α (incidentRadius e) := by
  change 4*(edgeDistance e)^(-α)=4*((((e.val.2.val-e.val.1.val-1:ℕ):ℝ)+1)^(-α))
  have lt : e.val.1.val<e.val.2.val := e.property
  have G : (1:ℕ) ≤ e.val.2.val-e.val.1.val := by omega
  have H : e.val.1.val ≤ e.val.2.val := lt.le
  rw [Nat.cast_sub G,Nat.cast_sub H,Nat.cast_one]
  unfold edgeDistance
  ring_nf

lemma incident_radius_inj_left {n : ℕ} (i : Fin n)
    {a b : LocalEdge n} (ha : a.val.1=i) (hb : b.val.1=i)
    (h : incidentRadius a=incidentRadius b) : a=b := by
  have aL : a.val.1.val<a.val.2.val := a.property
  have bL : b.val.1.val<b.val.2.val := b.property
  have h1 := congrArg Fin.val ha
  have h2 := congrArg Fin.val hb
  unfold incidentRadius at h
  refine Subtype.ext (Prod.ext (ha.trans hb.symm) (Fin.ext ?_))
  omega

lemma incident_radius_inj_right {n : ℕ} (i : Fin n)
    {a b : LocalEdge n} (ha : a.val.2=i) (hb : b.val.2=i)
    (h : incidentRadius a=incidentRadius b) : a=b := by
  have aL : a.val.1.val<a.val.2.val := a.property
  have bL : b.val.1.val<b.val.2.val := b.property
  have h1 := congrArg Fin.val ha
  have h2 := congrArg Fin.val hb
  unfold incidentRadius at h
  refine Subtype.ext (Prod.ext (Fin.ext ?_) (ha.trans hb.symm))
  omega

/-- One-site finite exterior tails are uniformly small in all translated boxes, with
the summable variance tail, and do not require summable absolute couplings. -/
theorem actual_finite_site_tail_mean (n : ℕ) (α β : ℝ) (ha : 1<α)
    (i : Fin n) (R : ℕ) (S : Finset (LocalEdge n))
    (hS : ∀ e∈S,(e.val.1=i∨e.val.2=i) ∧ R ≤ incidentRadius e) {δ : ℝ} (hδ : 0<δ) :
    (∫ p, |∑ e ∈ S,p.1 (internalEdge e)*
        (sign (p.2 (insideSite e.val.1))*sign (p.2 (insideSite e.val.2)))|
        ∂finiteJoint n α β)  ≤ 
      δ+2*distanceVarianceTail α R*((4*δ)⁻¹+|β|) := by
  let L := S.filter fun e=>e.val.1=i
  let Q := S.filter fun e=>e.val.1≠i
  have hL (e : LocalEdge n) (he : e∈L) : e.val.1=i := (Finset.mem_filter.mp he).2
  have hQ (e : LocalEdge n) (he : e∈Q) : e.val.2=i :=
    ((hS e (Finset.mem_filter.mp he).1).1).resolve_left (Finset.mem_filter.mp he).2
  have hLI : Set.InjOn incidentRadius (L : Set (LocalEdge n)) :=
    fun _ a _ b h=>incident_radius_inj_left i (hL _ a) (hL _ b) h
  have hQI : Set.InjOn incidentRadius (Q : Set (LocalEdge n)) :=
    fun _ a _ b h=>incident_radius_inj_right i (hQ _ a) (hQ _ b) h
  have hA (e : LocalEdge n) (he : e∈L) : R ≤ incidentRadius e :=
    (hS e (Finset.mem_filter.mp he).1).2
  have hB (e : LocalEdge n) (he : e∈Q) : R ≤ incidentRadius e :=
    (hS e (Finset.mem_filter.mp he).1).2
  have h₁ := distanceVarianceTail_bounds ha R (L.image incidentRadius)
    (fun j hj=>by obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hj; exact hA e he)
  have h₂ := distanceVarianceTail_bounds ha R (Q.image incidentRadius)
    (fun j hj=>by obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hj; exact hB e he)
  rw [Finset.sum_image hLI] at h₁
  rw [Finset.sum_image hQI] at h₂
  have HS : ∑ e ∈ S,(physicalVariance α e:ℝ)  ≤  2*distanceVarianceTail α R := by
    simp only [incident_variance_exact]
    have H : (∑ e ∈ L,distanceVariance α (incidentRadius e)) +
      (∑ e ∈ Q,distanceVariance α (incidentRadius e)) = ∑ e ∈ S,distanceVariance α (incidentRadius e) :=
      Finset.sum_filter_add_sum_filter_not S (fun e=>e.val.1=i) (fun e=>distanceVariance α (incidentRadius e))
    linarith
  have H := finite_joint_gaussian_tail n α β S hδ
  simp_rw [abs_mul,NNReal.abs_eq,← Finset.mul_sum] at H
  apply H.trans
  rw [div_eq_mul_inv]
  have HH := mul_le_mul_of_nonneg_right HS (show 0≤(4*δ)⁻¹+|β| by positivity)
  linarith only [HH,
    show δ+(∑ e ∈ S,(physicalVariance α e:ℝ))*(4*δ)⁻¹+|β| *(∑ e ∈ S,(physicalVariance α e:ℝ)) =
      δ+(∑ e ∈ S,(physicalVariance α e:ℝ))*((4*δ)⁻¹+|β|) by ring]

#print axioms actual_finite_site_tail_mean
end NishimoriCoexistence
