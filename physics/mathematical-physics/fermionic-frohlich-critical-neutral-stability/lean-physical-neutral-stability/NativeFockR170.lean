import NativeFockR169
noncomputable section
set_option maxHeartbeats 2300000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _
local instance :InnerProductSpace ℝ ℂ:=InnerProductSpace.rclikeToReal ℂ _

def physicalSpinInclusion {q:ℕ}(s:ι→Fin q):ℂ→L[ℂ]ComplexSpinTensor ι q:=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single s 1)

theorem physical_spin_inclusion_apply {q:ℕ}(s t:ι→Fin q)(c:ℂ):
    physicalSpinInclusion s c t=if t=s then c else 0:=by
  simp only [physicalSpinInclusion,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,
    PiLp.smul_apply,EuclideanSpace.single_apply]
  split <;> simp_all

def physicalSpinIncludeLp {q n:ℕ}(s:ι→Fin q):Lp ℂ 2 (physicalSectorMeasure ι n)→L[ℂ]PhysicalSectorL2 ι q n:=
  (physicalSpinInclusion s).compLpL 2 (physicalSectorMeasure ι n)

theorem physical_spin_include_ae {q n:ℕ}(s:ι→Fin q)(a:Lp ℂ 2 (physicalSectorMeasure ι n)):
    physicalSpinIncludeLp s a=ᵐ[physicalSectorMeasure ι n](fun x=>physicalSpinInclusion s (a x)):=
  ContinuousLinearMap.coeFn_compLpL (physicalSpinInclusion s) a

theorem physical_spin_proj_include {q n:ℕ}(s t:ι→Fin q)(a:Lp ℂ 2 (physicalSectorMeasure ι n)):
    physicalSpinLp t (physicalSpinIncludeLp s a)=if t=s then a else 0:=by
  by_cases h:t=s
  · subst t
    rw [if_pos rfl]
    apply Lp.ext
    filter_upwards [physical_spin_Lp_ae s (physicalSpinIncludeLp s a),physical_spin_include_ae s a] with x h1 h2
    rw [h1,h2,physical_spin_inclusion_apply,if_pos rfl]
  · rw [if_neg h]
    apply Lp.ext
    filter_upwards [physical_spin_Lp_ae t (physicalSpinIncludeLp s a),physical_spin_include_ae s a,Lp.coeFn_zero ℂ 2 (physicalSectorMeasure ι n)] with x h1 h2 h3
    rw [h1,h2,physical_spin_inclusion_apply,if_neg h]
    exact h3.symm

def physicalSpinAssemble {q n:ℕ}(a:(ι→Fin q)→Lp ℂ 2 (physicalSectorMeasure ι n)):PhysicalSectorL2 ι q n:=
  ∑s,physicalSpinIncludeLp s (a s)

theorem physical_spin_assemble_readout {q n:ℕ}(a:(ι→Fin q)→Lp ℂ 2 (physicalSectorMeasure ι n))(t:ι→Fin q):
    physicalSpinLp t (physicalSpinAssemble a)=a t:=by
  unfold physicalSpinAssemble
  rw [map_sum]
  simp_rw [physical_spin_proj_include]
  simp

theorem physical_spin_readouts_injective {q n:ℕ}(a b:PhysicalSectorL2 ι q n)
    (h:∀t:ι→Fin q,physicalSpinLp t a=physicalSpinLp t b):a=b:=by
  have H(t:ι→Fin q):∀ᵐ x ∂physicalSectorMeasure ι n,a x t=b x t:=by
    filter_upwards [physical_spin_Lp_ae t a,physical_spin_Lp_ae t b] with x h1 h2
    rw [←h1,←h2,h t]
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr H] with x hx
  ext t
  exact hx t

theorem physical_spin_readouts_assemble {q n:ℕ}(a:PhysicalSectorL2 ι q n):
    physicalSpinAssemble (fun s=>physicalSpinLp s a)=a:=by
  apply physical_spin_readouts_injective
  intro t
  rw [physical_spin_assemble_readout]

theorem physical_spin_readouts_norm {q n:ℕ}(a:PhysicalSectorL2 ι q n):
    ‖a‖^2=∑ s:ι→Fin q,‖physicalSpinLp s a‖^2:=by
  let μ:=physicalSectorMeasure ι n
  have ha:(Lp.memLp a).toLp (fun x=>a x)=a:=by apply Lp.ext;exact (Lp.memLp a).coeFn_toLp
  have h0:‖a‖^2=∫x,‖a x‖^2 ∂μ:=by
    have H:=lp_sq_norm_actual_integral (fun x=>a x) (Lp.memLp a)
    rwa [ha] at H
  have h1(s:ι→Fin q):‖physicalSpinLp s a‖^2=∫x,‖a x s‖^2 ∂μ:=by
    let v:=physicalSpinLp s a
    have hv:(Lp.memLp v).toLp (fun x=>v x)=v:=by apply Lp.ext;exact (Lp.memLp v).coeFn_toLp
    calc
      _=∫x,‖v x‖^2 ∂μ:=by
        have H:=lp_sq_norm_actual_integral (fun x=>v x) (Lp.memLp v)
        rwa [hv] at H
      _=_:=by
        apply integral_congr_ae
        filter_upwards [physical_spin_Lp_ae s a] with x hx
        change v x=a x s at hx
        rw [hx]
  rw [h0]
  simp_rw [h1,EuclideanSpace.norm_sq_eq]
  rw [integral_finset_sum]
  intro s _
  exact (physical_spin_component_memLp a s).integrable_norm_pow (by norm_num)

def physicalSectorSpinFourierMap {q n:ℕ}:PhysicalSectorL2 ι q n→L[ℂ]PhysicalSectorL2 ι q n:=
  ∑s:ι→Fin q, (physicalSpinIncludeLp s).comp
    ((physicalSectorScalarFourier (ι:=ι) n).toLinearIsometry.toContinuousLinearMap.comp (physicalSpinLp s))

theorem physical_sector_spin_fourier_readout {q n:ℕ}(g:PhysicalSectorL2 ι q n)(s:ι→Fin q):
    physicalSpinLp s (physicalSectorSpinFourierMap g)=physicalSectorScalarFourier (ι:=ι) n (physicalSpinLp s g):=by
  have H:physicalSectorSpinFourierMap g=physicalSpinAssemble (fun t=>physicalSectorScalarFourier (ι:=ι) n (physicalSpinLp t g)):=by
    unfold physicalSectorSpinFourierMap physicalSpinAssemble
    rw [ContinuousLinearMap.sum_apply]
    rfl
  rw [H,physical_spin_assemble_readout]

theorem physical_sector_spin_fourier_norm {q n:ℕ}(g:PhysicalSectorL2 ι q n):
    ‖physicalSectorSpinFourierMap g‖=‖g‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [physical_spin_readouts_norm,physical_spin_readouts_norm]
  simp_rw [physical_sector_spin_fourier_readout,LinearIsometryEquiv.norm_map]

def physicalSectorSpinFourierIsometry {q n:ℕ}:PhysicalSectorL2 ι q n→ₗᵢ[ℂ]PhysicalSectorL2 ι q n:=
  ⟨physicalSectorSpinFourierMap.toLinearMap,physical_sector_spin_fourier_norm⟩

theorem physical_sector_spin_fourier_surjective {q n:ℕ}:
    Function.Surjective (physicalSectorSpinFourierIsometry (ι:=ι) (q:=q) (n:=n)):=by
  intro y
  let a:=fun s:ι→Fin q=>(physicalSectorScalarFourier (ι:=ι) n).symm (physicalSpinLp s y)
  refine ⟨physicalSpinAssemble a,?_⟩
  apply physical_spin_readouts_injective
  intro s
  change physicalSpinLp s (physicalSectorSpinFourierMap (physicalSpinAssemble a))=_
  rw [physical_sector_spin_fourier_readout,physical_spin_assemble_readout]
  exact LinearIsometryEquiv.apply_symm_apply (physicalSectorScalarFourier (ι:=ι) n) _

/-- Actual complex-spin sector L² unitary, applying the ordinary partial
phonon Fourier transform separately to all finite spin components. -/
def physicalSectorSpinFourier {q n:ℕ}:PhysicalSectorL2 ι q n≃ₗᵢ[ℂ]PhysicalSectorL2 ι q n:=
  LinearIsometryEquiv.ofSurjective physicalSectorSpinFourierIsometry physical_sector_spin_fourier_surjective

theorem physical_sector_spin_fourier_unitary_readout {q n:ℕ}(g:PhysicalSectorL2 ι q n)(s:ι→Fin q):
    physicalSpinLp s (physicalSectorSpinFourier g)=physicalSectorScalarFourier (ι:=ι) n (physicalSpinLp s g):=
  physical_sector_spin_fourier_readout g s

end NeutralFrohlichFock
