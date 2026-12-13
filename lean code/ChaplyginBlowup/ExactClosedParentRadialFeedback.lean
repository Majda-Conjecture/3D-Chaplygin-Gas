import ChaplyginBlowup.SoundProfileExactParentClosedJet
import ChaplyginBlowup.AcousticFluxDerivatives
import ChaplyginBlowup.AcousticOriginalResidualIdentity
import ChaplyginBlowup.CoupledInverseThreshold
import ChaplyginBlowup.BoundedManuscriptRadialEnvelope
import ChaplyginBlowup.AcousticWeightedSourceCost

/-! On an exact parent, the two physical time coefficients follow from
its spatial radial envelope and the exact sound equations. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 9500000 in
/-- Use the actual spatial envelope of the exact parent to obtain all the
radial coefficients of its mean inverse. The dimensional factor depends
only on the upper sound and velocity bounds. -/
theorem exactParent_radialFeedback_of_spatial
    {T D Vmax : ℝ} (hT : 0 < T) (hD : 0 ≤ D)
    {O : Set SpaceTime} (hO : IsOpen O) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ 1 c O) (hv : ContDiffOn ℝ 1 v O)
    (B : ℝ → ℝ) (hB : ∀ r, 0 ≤ B r) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let K := max 2 (3*D+Vmax)
    S ⊆ O → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ v S →
    SoundEquations (fun t x => v (t,x)) (fun t x => c (t,x)) T →
    (∀ z ∈ S, 0 < c z ∧ c z ≤ D ∧ ‖v z‖ ≤ Vmax) →
    (∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
      ‖velocityJacobian v (t,x)‖ ≤ B ‖x‖) →
    EqOn (relativeMassResidual (fun z => (c z)⁻¹) v) 0 S ∧
    ∀ t ∈ Ioo (0:ℝ) T, ∀ x,
      |timePartial c (t,x)| ≤ K*B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ K*B ‖x‖ ∧
      ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ K*B ‖x‖ ∧ ‖velocityJacobian v (t,x)‖ ≤ K*B ‖x‖ ∧
      2*‖velocityJacobian v (t,x)‖+|relativeMassResidual (fun z => (c z)⁻¹) v (t,x)| ≤ K*B ‖x‖ := by
  intro S K hSO hcS hvS hExact hRange hSpatial
  let W (z : SpaceTime) : SoundState := (v z,c z)
  have hres := soundJetResidualWithin_eqOn_zero_of_soundEquations hT v c (hvS.prodMk hcS) hExact
  have hDiffC (z : SpaceTime) (hz : z ∈ S) : DifferentiableAt ℝ c z :=
    (hc.contDiffAt (hO.mem_nhds (hSO hz))).differentiableAt one_ne_zero
  have hDiffV (z : SpaceTime) (hz : z ∈ S) : DifferentiableAt ℝ v z :=
    (hv.contDiffAt (hO.mem_nhds (hSO hz))).differentiableAt one_ne_zero
  have hLaws (z : SpaceTime) (hz : z ∈ S) :
      materialDerivative v c z = c z*spatialDivergence v z ∧
      materialDerivative v v z = c z • spatialGradient c z := by
    have hw := (hDiffV z hz).prodMk (hDiffC z hz)
    have hJ : fderivWithin ℝ W S z = fderiv ℝ W z :=
      hw.fderivWithin (((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) z hz)
    have h := hres hz
    change soundJetResidual (W z) (fderivWithin ℝ W S z) = (0,0) at h
    rw [hJ,soundJetResidual_eq_soundResidual (hDiffV z hz) (hDiffC z hz)] at h
    exact ⟨sub_eq_zero.mp (congrArg Prod.snd h),sub_eq_zero.mp (congrArg Prod.fst h)⟩
  have hMass : EqOn (relativeMassResidual (fun z => (c z)⁻¹) v) 0 S := by
    intro z hz
    have hp := (hRange z hz).1.ne'
    change relativeMassResidual (fun y => (c y)⁻¹) v z = (0:ℝ)
    rw [relativeMassResidual_inv_sound_of_ne_zero hp,(hLaws z hz).1,
      mul_div_cancel_left₀ _ hp,sub_self]
  refine ⟨hMass,?_⟩
  intro t ht x
  let z : SpaceTime := (t,x)
  let Jv := velocityJacobian v z
  let Jc := fderiv ℝ (fun y => c (t,y)) x
  have hz : z ∈ S := ⟨Ioo_subset_Icc_self ht,mem_univ x⟩
  obtain ⟨hcpos,hcD,hvMax⟩ := hRange z hz
  have hcs : ‖c z‖ ≤ D := by simpa only [Real.norm_of_nonneg hcpos.le] using hcD
  obtain ⟨hJc,hJv⟩ := hSpatial t ht x
  have hvd := hDiffV z hz
  have hcd := hDiffC z hz
  have hSlice : ∀ e : Space, fderiv ℝ v z (0,e) = Jv e := by
    intro e
    exact congrArg (fun L : Space →L[ℝ] Space => L e)
      (hvd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv.symm
  have hDiv : ‖spatialDivergence v z‖ ≤ 3*‖Jv‖ := by
    calc
      _ ≤ ∑ i : Fin 3, ‖fderiv ℝ v z (0,axis i)‖ := divergence_spatial_bound hvd
      _ = ∑ i : Fin 3, ‖Jv (axis i)‖ := Finset.sum_congr rfl fun i _ => congrArg norm (hSlice (axis i))
      _ ≤ ∑ _ : Fin 3, ‖Jv‖ := Finset.sum_le_sum fun i _ => by
        simpa [axis,PiLp.norm_single] using Jv.le_opNorm (axis i)
      _ = _ := by simp
  have hSound : fderiv ℝ c z (1,0)+Jc (v z) = c z*spatialDivergence v z :=
    (materialDerivative_eq_time_add_spatial_of_differentiableAt hcd).symm.trans (hLaws z hz).1
  have hSpeed : fderiv ℝ v z (1,0)+Jv (v z) = c z • gradient (fun y => c (t,y)) x := by
    have h := (materialDerivative_eq_time_add_spatial_of_differentiableAt hvd).symm.trans (hLaws z hz).2
    have hGrad : spatialGradient c z = gradient (fun y => c (t,y)) x := spatialGradient_slice hcd
    rw [hGrad] at h
    exact h
  have hB₀ := hB ‖x‖
  have hK₀ : 0 ≤ K := zero_le_two.trans (le_max_left _ _)
  have hKB : B ‖x‖ ≤ K*B ‖x‖ := le_mul_of_one_le_left hB₀ (one_le_two.trans (le_max_left _ _))
  have hWeight : (3*D+Vmax)*B ‖x‖ ≤ K*B ‖x‖ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hB₀
  have hTimeC : ‖fderiv ℝ c z (1,0)‖ ≤ K*B ‖x‖ := by
    rw [eq_sub_of_add_eq hSound]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact (add_le_add (mul_le_mul hcs (hDiv.trans (mul_le_mul_of_nonneg_left hJv (by norm_num)))
      (norm_nonneg _) hD) ((Jc.le_opNorm _).trans (mul_le_mul hJc hvMax (norm_nonneg _) hB₀))).trans
      ((by ring : D*(3*B ‖x‖)+B ‖x‖*Vmax = (3*D+Vmax)*B ‖x‖).le.trans hWeight)
  have hTimeV : ‖fderiv ℝ v z (1,0)‖ ≤ K*B ‖x‖ := by
    rw [eq_sub_of_add_eq hSpeed]
    have hGrad : ‖gradient (fun y => c (t,y)) x‖ = ‖Jc‖ := LinearIsometryEquiv.norm_map _ _
    apply (norm_sub_le _ _).trans
    rw [norm_smul,hGrad]
    apply (add_le_add (mul_le_mul hcs hJc (norm_nonneg _) hD)
      ((Jv.le_opNorm _).trans (mul_le_mul hJv hvMax (norm_nonneg _) hB₀))).trans
    exact (show D*B ‖x‖+B ‖x‖*Vmax ≤ (3*D+Vmax)*B ‖x‖ by
      nlinarith only [mul_nonneg hD hB₀]).trans hWeight
  refine ⟨hTimeC,hTimeV,hJc.trans hKB,hJv.trans hKB,?_⟩
  rw [show relativeMassResidual (fun z => (c z)⁻¹) v (t,x) = 0 from hMass hz,abs_zero,add_zero]
  exact mul_le_mul (le_max_left _ _) hJv (norm_nonneg _) hK₀

set_option maxHeartbeats 8000000 in
/-- Clip the spatial envelope at a genuine spatial derivative cap before
using the PDE. This gives a bounded envelope with the same two radial
moments up to the single factor fixed by the state range. -/
theorem exists_exactParent_boundedRadialFeedback_of_spatial
    {T D Vmax M δ : ℝ} (hT : 0 < T) (hD : 0 ≤ D) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    {O : Set SpaceTime} (hO : IsOpen O) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ 1 c O) (hv : ContDiffOn ℝ 1 v O)
    (B : ℝ → ℝ) (hBm : Measurable B) (hMono : AntitoneOn B (Ioi 0)) (hB : ∀ r, 0 ≤ B r) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let μ := volume.restrict (Ioi (0:ℝ))
    let K := max 2 (3*D+Vmax)
    S ⊆ O → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ v S →
    SoundEquations (fun t x => v (t,x)) (fun t x => c (t,x)) T →
    (∀ z ∈ S, 0 < c z ∧ c z ≤ D ∧ ‖v z‖ ≤ Vmax) →
    (∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ M ∧ ‖velocityJacobian v (t,x)‖ ≤ M) →
    (∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
      ‖velocityJacobian v (t,x)‖ ≤ B ‖x‖) →
    eLpNorm B 1 μ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 μ ≤ ENNReal.ofReal δ →
    EqOn (relativeMassResidual (fun z => (c z)⁻¹) v) 0 S ∧
    ∃ E : ℝ → ℝ, Measurable E ∧ AntitoneOn E (Ioi 0) ∧ (∀ r, 0 ≤ E r ∧ E r ≤ K*M) ∧
      IntegrableOn E (Ioi 0) ∧
      (∀ t ∈ Ioo (0:ℝ) T, ∀ x,
        |timePartial c (t,x)| ≤ E ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ E ‖x‖ ∧
        ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ E ‖x‖ ∧ ‖velocityJacobian v (t,x)‖ ≤ E ‖x‖ ∧
        2*‖velocityJacobian v (t,x)‖+|relativeMassResidual (fun z => (c z)⁻¹) v (t,x)| ≤ E ‖x‖) ∧
      eLpNorm E 1 μ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm E 4 μ ≤ ENNReal.ofReal (K*δ) ∧
      T*(eLpNorm E 4 μ).toReal^(4/3:ℝ) ≤ (K*δ)^(4/3:ℝ) := by
  intro S μ K hSO hcS hvS hExact hRange hCap hSpatial hBudget
  obtain ⟨A,hAm,hAMono,hA,hAmax,hAn,hLift⟩ :=
    exists_bounded_physical_radial_envelope hBm hMono (fun r _ => hB r) hM
  have hSpace (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
      ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ A ‖x‖ ∧ ‖velocityJacobian v (t,x)‖ ≤ A ‖x‖ :=
    ⟨hLift _ _ (hCap t ht x).1 (fun _ => (hSpatial t ht x).1),
      hLift _ _ (hCap t ht x).2 (fun _ => (hSpatial t ht x).2)⟩
  obtain ⟨hMass,hFields⟩ := exactParent_radialFeedback_of_spatial hT hD hO hc hv A hA hSO hcS hvS
    hExact hRange hSpace
  have hK : 0 ≤ K := zero_le_two.trans (le_max_left _ _)
  let E : ℝ → ℝ := K • A
  have hMeas : Measurable E := hAm.const_smul K
  have hBudgetE : eLpNorm E 1 μ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm E 4 μ ≤ ENNReal.ofReal (K*δ) := by
    have hBudgetA : eLpNorm A 1 μ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm A 4 μ ≤ ENNReal.ofReal δ :=
      (add_le_add (hAn 1) (mul_le_mul_of_nonneg_left (hAn 4) bot_le)).trans hBudget
    change eLpNorm (K • A) 1 μ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm (K • A) 4 μ ≤ ENNReal.ofReal (K*δ)
    rw [radial_inverse_budget_smul,Real.enorm_of_nonneg hK,ENNReal.ofReal_mul hK]
    exact mul_le_mul_of_nonneg_left hBudgetA bot_le
  exact ⟨hMass,E,hMeas,fun _ hr _ hs h => mul_le_mul_of_nonneg_left (hAMono hr hs h) hK,
    fun r => ⟨mul_nonneg hK (hA r),mul_le_mul_of_nonneg_left (hAmax r) hK⟩,
    memLp_one_iff_integrable.mp ⟨hMeas.aestronglyMeasurable,
      (le_self_add.trans hBudgetE).trans_lt ENNReal.ofReal_lt_top⟩,
    hFields,hBudgetE,(radial_acousticMoment_le_of_small_envelope hT (mul_nonneg hK hδ) E hBudgetE).2⟩

end ChaplyginBlowup.Acoustic
