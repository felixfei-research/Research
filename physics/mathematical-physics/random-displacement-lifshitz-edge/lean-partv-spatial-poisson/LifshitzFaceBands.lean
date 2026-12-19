import LifshitzMarkedMatch
open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators NNReal
namespace LifshitzEnergy

def faceList {κ : Type*} {d : ℕ} (J : Finset κ) : Finset (κ×(Fin d×Bool)) :=
  J.product Finset.univ

def faceHeight {κ : Type*} {d : ℕ} (lo hi : κ→Fin d→ℝ) (j : κ×(Fin d×Bool)) : ℝ :=
  if j.2.2 then lo j.1 j.2.1 else hi j.1 j.2.1

noncomputable def faceSlice {ι κ : Type*} {d : ℕ} (B : Finset ι) (mark : ι→Fin d→ℝ)
    (lo hi : κ→Fin d→ℝ) (eps : ℝ) (e : κ×(Fin d×Bool)) : Finset ι :=
  @Finset.filter ι (fun p=>mark p e.2.1∈Ioc (faceHeight lo hi e-eps) (faceHeight lo hi e+eps))
    (Classical.decPred _) B

variable {Ω : Type*} [MeasurableSpace Ω]

def spatialFaceEvent {ι κ : Type*} {d : ℕ} (B : Finset ι) (X : ι→Ω→ℝ) (mark : ι→Fin d→ℝ)
    (J : Finset κ) (lo hi : κ→Fin d→ℝ) (Q eps : ℝ) : Set Ω :=
  ⋃ e∈faceList (d:=d) J, ⋃ p∈faceSlice B mark lo hi eps e, {ω | X p ω≤Q+eps}

lemma spatial_face_event_measurable {ι κ : Type*} {d : ℕ} (B : Finset ι)
    {X : ι→Ω→ℝ} (hX : ∀ i,Measurable (X i)) (mark : ι→Fin d→ℝ)
    (J : Finset κ) (lo hi : κ→Fin d→ℝ) (Q eps : ℝ) :
    MeasurableSet (spatialFaceEvent B X mark J lo hi Q eps) := by
  apply MeasurableSet.biUnion (faceList J).finite_toSet.countable
  intro e _
  exact MeasurableSet.biUnion (faceSlice B mark lo hi eps e).finite_toSet.countable
    (fun i _=>measurableSet_le (hX i) measurable_const)

omit [MeasurableSpace Ω] in
lemma no_spatial_faces {ι κ : Type*} {d : ℕ} {B : Finset ι} {X : ι→Ω→ℝ} {mark : ι→Fin d→ℝ}
    {J : Finset κ} {lo hi : κ→Fin d→ℝ} {Q eps : ℝ} {ω : Ω}
    (hω : ω∉spatialFaceEvent B X mark J lo hi Q eps) {p : ι} (hp : p∈B)
    (hpQ : X p ω≤Q+eps) {j : κ} (hj : j∈J) :
    avoidsBoxFaces eps (lo j) (hi j) (mark p) := by
  intro i
  have hEvent (b : Bool) :
      mark p i∉Ioc (faceHeight lo hi (j,i,b)-eps) (faceHeight lo hi (j,i,b)+eps) := by
    intro hFace
    apply hω
    refine mem_iUnion.mpr ⟨(j,i,b),mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩,?_⟩⟩
    exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨by simpa [faceSlice,hp] using hFace,hpQ⟩⟩
  exact ⟨by simpa [faceHeight,avoidsBoundary] using hEvent true,
    by simpa [faceHeight,avoidsBoundary] using hEvent false⟩

/-- The elementary form of the spatial centre mesh estimate at physical
cutoffs; interval strips intersected with the cube have width at most
twice the strip radius. This is a physical-cutoff estimate, not a
marked Poisson law or eventual true eigenfunction matching. -/
def PhysicalFaceCalibration {ι : Type*} {d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ→Finset ι) (m : ℕ→ι→Ω→ℝ) (mark : ℕ→ι→Fin d→ℝ) (N : ℝ→ℝ) (V : ℕ→ℝ) : Prop :=
  ∀ (q : ℝ),0<q→∀ (eps : ℝ),0<eps→∀ (i : Fin d) (c ζ : ℝ),0<ζ→
    ∀ᶠ n in atTop,
       (∑ p∈@Finset.filter ι (fun p=>mark n p i∈Ioc (c-eps) (c+eps))
         (Classical.decPred _) (B n),blockCutProb μ (m n p) (physicalQuantile N (V n) q))≤2*eps*q+ζ

theorem spatial_boundary_strips_small {ι κ : Type*} {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℕ→Finset ι)
    (m : ℕ→ι→Ω→ℝ) (mark : ℕ→ι→Fin d→ℝ) (N : ℝ→ℝ) (V : ℕ→ℝ)
    (hN : Monotone N) (hV : ∀ n,0≤V n)
    (hQ : ∀ x>0,Tendsto (fun n=>unfolded N (V n) (physicalQuantile N (V n) x)) atTop (𝓝 x))
    (hMesh : PhysicalFaceCalibration μ B m mark N V)
    (J : Finset κ) (lo hi : κ→Fin d→ℝ)
    {Q eps ζ : ℝ} (hQ0 : 0≤Q) (heps : 0<eps) (heps1 : eps<1) (hζ : 0<ζ) :
    ∀ᶠ n in atTop,
      μ.real (spatialFaceEvent (B n) (fun p ω=>unfolded N (V n) (m n p ω))
        (mark n) J lo hi Q eps)≤((faceList (d:=d) J).card:ℝ)*(2*eps*(Q+1)+ζ) := by
  classical
  let F := faceList (d:=d) J
  have hCut := (hQ (Q+1) (by positivity)).eventually (lt_mem_nhds (by linarith : Q+eps<Q+1))
  have hR (e : κ×(Fin d×Bool)) :
      ∀ᶠ n in atTop,
       (∑ p∈faceSlice (B n) (mark n) lo hi eps e,blockCutProb μ (m n p) (physicalQuantile N (V n) (Q+1)))
        ≤2*eps*(Q+1)+ζ :=
    hMesh (Q+1) (by positivity) eps heps e.2.1 (faceHeight lo hi e) ζ hζ
  have hF : ∀ᶠ n in atTop,∀ e∈F,
      (∑ p∈faceSlice (B n) (mark n) lo hi eps e,blockCutProb μ (m n p) (physicalQuantile N (V n) (Q+1)))
        ≤2*eps*(Q+1)+ζ := (eventually_all_finset F).2 (fun e _=>hR e)
  filter_upwards [hCut,hF] with n hcn hb
  refine (measureReal_biUnion_finset_le F _).trans ?_
  rw [←nsmul_eq_mul,←Finset.sum_const]
  refine Finset.sum_le_sum fun e he=> (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun p hp=>?_ )).trans (hb e he)
  exact measureReal_mono (fun ω hω=>(unfolded_bracket hN (hV n) (lo:=m n p ω)
    (y:=Q+eps) hω hcn).2 hω)

end LifshitzEnergy
