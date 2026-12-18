import MZAmbientDysonSufficiency
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MZRawAmbientSuff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuous_prim_on_pos {f : ℝ → H} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (MZRaw.prim f) (Ici 0) := by
  let g := fun s => f (max s 0)
  have hg : Continuous g := hf.comp_continuous (continuous_id.max continuous_const)
    (fun s => show 0 ≤ max s 0 from le_max_right s 0)
  apply (continuous_iff_continuousAt.mpr fun s => (MZRaw.prim_der hg s).continuousAt).continuousOn.congr
  intro t ht
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (show 0 ≤ t from ht)] at hs
  change f s = f (max s 0)
  rw [max_eq_left hs.1]

theorem correction_raw (K : Submodule ℂ H) [K.HasOrthogonalProjection] (hK : IsClosed (K : Set H))
    (L : H →ₗ.[ℂ] H) (hL : L.IsClosed)
    (hA : (MZYosida.rawCompression K L).IsClosed)
    (S : ℝ → K →L[ℂ] K) (hS : MZRawDyson.SemigroupOnPositive S)
    (hG : MZRawDyson.GeneratedBy (MZYosida.rawCompression K L) S) {T : ℝ} (b : L.domain) :
    let z : K := ⟨K.starProjection (L b), K.starProjection_apply_mem _⟩
    MZAmbient.rawAllH K L T (b:H) (fun t => (b:H) + MZRaw.prim (fun s => (S s z:H)) t) := by
  dsimp only
  let z : K := ⟨K.starProjection (L b), K.starProjection_apply_mem _⟩
  let v := fun t => (S t z:H)
  let w := fun t => (b:H) + MZRaw.prim v t
  change MZAmbient.rawAllH K L T (b:H) w
  obtain ⟨g,hgc,hg⟩ := MZDysonAmbient.correction_graph K hK L hL hA S hS hG b
  have hv : ContinuousOn v (Ici 0) := continuous_subtype_val.comp_continuousOn (hS.1 z)
  have hw : ContinuousOn w (Ici 0) := continuousOn_const.add (continuous_prim_on_pos hv)
  have hsub (t : ℝ) (ht : 0 ≤ t) : Icc 0 t ⊆ Ici 0 := fun _ hs => hs.1
  have hin {f : ℝ → H} (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
      IntervalIntegrable f volume 0 t := (hf.mono (hsub t ht)).intervalIntegrable_of_Icc ht
  refine ⟨hw.mono (fun _ hs => hs.1),?_⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with he|hp
  · rw [← he]
    refine ⟨0,?_,?_⟩
    · exact intervalIntegral.integral_same.symm
    · simp [w,MZRaw.prim]
  · have hInt := MZRawDyson.graph_interval_integral L.graph hL hp w g
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hin hw ht.1))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hin hgc ht.1))
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => (hg s hs.1.le).1)
    obtain ⟨u,hu,hug⟩ := L.mem_graph_iff.mp hInt
    refine ⟨u,hu,?_⟩
    change (b:H) + MZRaw.prim v t = (b:H) + K.starProjection (L u)
    apply congrArg ((b:H) + ·)
    change MZRaw.prim v t = K.starProjection (L u)
    change L u = ∫ s in (0:ℝ)..t, g s at hug
    rw [hug,← K.starProjection.intervalIntegral_comp_comm (hin hgc ht.1)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact (hg s hs.1).2.symm

/-- Theorem 1: raw all-ambient sufficiency under (R.1) and the observed
    range condition, without (R.2) or any assumption on closure of PL. -/
theorem theorem1_raw_ambient_sufficiency
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (hK : IsClosed (K : Set H))
    (L : H →ₗ.[ℂ] H) (hL : L.IsClosed) {T ω lam : ℝ} (hl : ω < lam)
    (hd : ∀ x : L.domain, (inner ℂ (x:H) (L x)).re ≤ ω * ‖(x:H)‖^2)
    (hR : ∀ z : K, ∃ a : L.domain, (a:H) ∈ K ∧
      lam • (a:H) - K.starProjection (L a) = (z:H))
    (he : ∀ e : Kᗮ, ∃ u : L.domain, MZAmbient.ObsP K u.1 = (e:H)) :
    ∃ (S : ℝ → K →L[ℂ] K) (D : Kᗮ →L[ℂ] H × H),
      MZRawDyson.SemigroupOnPositive S ∧
      MZRawDyson.GeneratedBy (MZYosida.rawCompression K L) S ∧
      (∀ t ≥ 0, ∀ x, ‖S t x‖ ≤ Real.exp (ω*t) * ‖x‖) ∧
      (∀ e, D e ∈ L.graph) ∧ (∀ e, MZAmbient.ObsP K (D e).1 = (e:H)) ∧
      ∀ x : H, ∃ y z : K,
        let b := D (MZAmbient.toObserved K x)
        (y:H) = x-b.1 ∧ (z:H) = K.starProjection b.2 ∧
          MZAmbient.rawAllH K L T x
            (fun t => b.1 + (S t y:H) + MZRaw.prim (fun s => (S s z:H)) t) := by
  obtain ⟨hA,_,S,hS,hG,hb,hr⟩ := MZYosida.theorem1_raw_range_sufficiency K hK L hl hd hR
  obtain ⟨D,hD,hDO⟩ := MZAmbient.observed_graph_lift K L hL he
  refine ⟨S,D,hS,hG,hb,hD,hDO,?_⟩
  intro x
  let d := D (MZAmbient.toObserved K x)
  have hObs : MZAmbient.ObsP K d.1 = MZAmbient.ObsP K x := hDO _
  obtain ⟨b,hb₁,hb₂⟩ := L.mem_graph_iff.mp (hD (MZAmbient.toObserved K x))
  change (b:H) = d.1 at hb₁
  change L b = d.2 at hb₂
  have hy : x - (b:H) ∈ K := by
    apply K.starProjection_eq_self_iff.mp
    have hh := (MZAmbient.ObsP K).map_sub x (b:H)
    rw [show MZAmbient.ObsP K (b:H) = MZAmbient.ObsP K x by rw [hb₁,hObs],sub_self] at hh
    change x - (b:H) - K.starProjection (x-(b:H)) = 0 at hh
    exact (sub_eq_zero.mp hh).symm
  let y : K := ⟨x-b.1,hy⟩
  let z : K := ⟨K.starProjection (L b),K.starProjection_apply_mem _⟩
  let w := fun t => (b:H) + MZRaw.prim (fun s => (S s z:H)) t
  have hC : MZAmbient.rawAllH K L T (b:H) w := correction_raw K hK L hL hA S hS hG b
  have hY : MZAmbient.rawAllH K L T (y:H) (fun t => (S t y:H)) := by
    refine ⟨(continuous_subtype_val.comp_continuousOn (hS.1 y)).mono (fun _ hs => hs.1),?_⟩
    intro t ht
    obtain ⟨u,_,hup,hu⟩ := hr y t ht.1
    exact ⟨u,hup,hu⟩
  have hsum := MZAmbient.raw_add hC hY
  have hxy : (b:H) + (y:H) = x := by change (b:H) + (x-(b:H)) = x; abel
  rw [hxy] at hsum
  refine ⟨y,z,?_,?_,?_⟩
  · change x-(b:H) = x-d.1
    rw [hb₁]
  · change K.starProjection (L b) = K.starProjection d.2
    rw [hb₂]
  · change MZAmbient.rawAllH K L T x (fun t => d.1 + (S t y:H) + MZRaw.prim (fun s => (S s z:H)) t)
    convert hsum using 1
    ext t
    change d.1 + _ + _ = (b:H) + _ + _
    rw [hb₁]
    abel
end MZRawAmbientSuff
