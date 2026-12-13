import ChaplyginBlowup.LongitudinalSymbolOnMovingLabels
import ChaplyginBlowup.SoundLongitudinalProfile
import ChaplyginBlowup.ClosedParameterIntegral

/-! Construct the next longitudinal profile by the manuscript's angular
integral. Invert the symbol only on the compact moving support; no
global lower bound on its normal or on the sound field is required. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open Angle

set_option maxHeartbeats 2500000 in
theorem longitudinal_primitive_on_moving_support {T p : ℝ} (ht : 0 < T) (hp : 0 < p)
    {K : Set Space} (hK : IsCompact K) (X Y m : SpaceTime → Space) (c : SpaceTime → ℝ)
    (R : SoundProfile) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let P (e : SpaceTime × ℝ) := -phaseAcousticInverse (c e.1) (m e.1)
      (normalizedPrimitive p (fun θ => R (e.1,θ)) e.2)
    ContinuousOn X S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ c S →
    (∀ t ∈ I, ∀ x, X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ y ∈ K, c (t,X (t,y)) ≠ 0 ∧ m (t,X (t,y)) ≠ 0) →
    ContDiffOn ℝ ∞ R Ω → (∀ e ∈ Ω, Y e.1 ∉ K → R e = 0) →
    (∀ z ∈ S, Function.Periodic (fun θ => R (z,θ)) p ∧ averageOf p (fun θ => R (z,θ)) = 0) →
    ContDiffOn ℝ ∞ P Ω ∧ (∀ e ∈ Ω, Y e.1 ∉ K → P e = 0) ∧
    (∀ z ∈ S, Function.Periodic (fun θ => P (z,θ)) p ∧ averageOf p (fun θ => P (z,θ)) = 0) ∧
    (∀ z ∈ S, ∀ θ, HasDerivAt (fun β => P (z,β)) (-phaseAcousticInverse (c z) (m z) (R (z,θ))) θ) ∧
    ∀ z ∈ S, ∀ θ, (∃ a : ℝ, (R (z,θ)).fst = a • m z) →
      (-c z) • soundExchange (m z) (deriv (fun β => P (z,β)) θ)+R (z,θ) = 0 := by
  intro I S Ω P cx sm sc inv nz sR off angular
  let b (z : SpaceTime) := (c z*‖m z‖^2)⁻¹ • m z
  let L (v : Space) : SoundState →L[ℝ] SoundState :=
    ((snd ℝ Space ℝ).smulRight v).prod ((innerSL ℝ v).comp (fst ℝ Space ℝ))
  have point (z : SpaceTime) (u : SoundState) : L (b z) u = -phaseAcousticInverse (c z) (m z) u := by
    apply Prod.ext
    · change u.snd • ((c z*‖m z‖^2)⁻¹ • m z) = -((-u.snd/(c z*‖m z‖^2)) • m z)
      simp [smul_smul,div_eq_mul_inv]
    · change ⟪(c z*‖m z‖^2)⁻¹ • m z,u.fst⟫_ℝ = -(-⟪m z,u.fst⟫_ℝ/(c z*‖m z‖^2))
      simp [real_inner_smul_left,div_eq_mul_inv,mul_comm]
  let U (e : SpaceTime × ℝ) := normalizedPrimitive p (fun θ => R (e.1,θ)) e.2
  have sU : ContDiffOn ℝ ∞ U Ω := normalizedPrimitive_contDiffOn_product
    (isClosed_Icc.prod isClosed_univ) ((convex_Icc _ _).prod convex_univ)
    ((uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ) hp.le sR
  have outside (z : SpaceTime) (hz : z ∈ S) (hy : Y z ∉ K) (θ : ℝ) : U (z,θ) = 0 := by
    have zero : (fun β => R (z,β)) = (fun _ => (0 : SoundState)) :=
      funext (fun β => off (z,β) ⟨hz,mem_univ β⟩ hy)
    change normalizedPrimitive p (fun β => R (z,β)) θ = 0
    rw [zero]
    simp only [normalizedPrimitive,averageOf,intervalIntegral.integral_zero,smul_zero,sub_zero]
  obtain ⟨B,sB,near⟩ := exists_smooth_longitudinal_inverse_on_labels ht hK X Y m c cx sc sm inv nz
  have lift := sB.comp contDiff_fst.contDiffOn (show MapsTo (Prod.fst : SpaceTime × ℝ → SpaceTime) Ω S from fun _ h => h.1)
  have agree (e : SpaceTime × ℝ) (he : e ∈ Ω) : P e = L (B e.1) (U e) := by
    change -phaseAcousticInverse (c e.1) (m e.1) (U e) = _
    rw [← point]
    by_cases hy : Y e.1 ∈ K
    · rw [(near e.1 he.1 hy).self_of_nhdsWithin he.1]
    · rw [outside e.1 he.1 hy e.2,map_zero,map_zero]
  have smoothP : ContDiffOn ℝ ∞ P Ω :=
    ((sU.snd.smul lift).prodMk (lift.inner ℝ sU.fst)).congr (fun e he => agree e he)
  have source (z : SpaceTime) (hz : z ∈ S) : Continuous (fun θ : ℝ => R (z,θ)) :=
    continuousOn_univ.mp (sR.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun θ _ => ⟨hz,mem_univ θ⟩))
  have form (z : SpaceTime) : (fun θ => P (z,θ)) = L (b z) ∘ normalizedPrimitive p (fun β => R (z,β)) :=
    funext (fun θ => (point z _).symm)
  have du (z : SpaceTime) (hz : z ∈ S) (θ : ℝ) : HasDerivAt (fun β => P (z,β)) (-phaseAcousticInverse (c z) (m z) (R (z,θ))) θ := by
    rw [form z,← point]
    exact (L (b z)).hasFDerivAt.comp_hasDerivAt θ (normalizedPrimitive_hasDerivAt p (source z hz) θ)
  refine ⟨smoothP,fun e he hy => (agree e he).trans (by rw [outside e.1 he.1 hy e.2,map_zero]),?_,du,?_⟩
  · intro z hz
    rw [form z]
    have per := normalizedPrimitive_periodic hp (source z hz) (angular z hz).1 (angular z hz).2
    have cont : Continuous (normalizedPrimitive p (fun θ => R (z,θ))) := continuous_iff_continuousAt.mpr
      (fun θ => (normalizedPrimitive_hasDerivAt p (source z hz) θ).continuousAt)
    refine ⟨fun θ => congrArg (L (b z)) (per θ),?_⟩
    unfold averageOf
    simp only [Function.comp_apply]
    rw [(L (b z)).intervalIntegral_comp_comm (cont.intervalIntegrable _ _),← map_smul]
    change L (b z) (averageOf p (normalizedPrimitive p (fun θ => R (z,θ)))) = 0
    rw [averageOf_normalizedPrimitive hp (source z hz),map_zero]
  · intro z hz θ parallel
    rw [(du z hz θ).deriv]
    by_cases hy : Y z ∈ K
    · obtain ⟨cn,mn⟩ := nz z.1 hz.1 (Y z) hy
      rw [inv z.1 hz.1 z.2] at cn mn
      have absorb := soundFast_acousticInverse cn mn (R (z,θ))
      obtain ⟨a,par⟩ := parallel
      have actual : (-c z) • soundExchange (m z) (phaseAcousticInverse (c z) (m z) (R (z,θ))) = R (z,θ) := by
        rw [absorb]
        apply Prod.ext
        · change (⟪m z,(R (z,θ)).fst⟫_ℝ/‖m z‖^2) • m z = (R (z,θ)).fst
          rw [par,real_inner_smul_right,real_inner_self_eq_norm_sq,
            mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr mn))]
        · rfl
      have neg (a : SoundState) : soundExchange (m z) (-a) = -soundExchange (m z) a := by
        apply Prod.ext <;> simp [soundExchange]
      rw [neg,smul_neg,actual,neg_add_cancel]
    · rw [off (z,θ) ⟨hz,mem_univ θ⟩ hy]
      simp [phaseAcousticInverse,soundExchange]

end ChaplyginBlowup.Acoustic
