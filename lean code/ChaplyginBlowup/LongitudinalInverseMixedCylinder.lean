import ChaplyginBlowup.LongitudinalMultiplierCylinderWords
import ChaplyginBlowup.LongitudinalSymbolOnMovingLabels

/-! Mixed derivatives of the actual inverse acoustic symbol on the moving
support. Only derivatives of the physical coefficient there enter the
two bounds, including at the end faces of the time slab. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

private def longitudinalExchange : Space →L[ℝ] SoundState →L[ℝ] SoundState :=
  let exchange (b : Space) : SoundState →L[ℝ] SoundState :=
    ((toSpanSingleton ℝ b).comp (snd ℝ Space ℝ)).prod ((innerSL ℝ b).comp (fst ℝ Space ℝ))
  let L : Space →ₗ[ℝ] (SoundState →L[ℝ] SoundState) := {
    toFun := exchange
    map_add' := by
      intro b d
      apply ContinuousLinearMap.ext
      intro u
      change (u.snd • (b+d),⟪b+d,u.fst⟫_ℝ) = (u.snd • b,⟪b,u.fst⟫_ℝ)+(u.snd • d,⟪d,u.fst⟫_ℝ)
      rw [smul_add,inner_add_left,Prod.mk_add_mk]
    map_smul' := by
      intro a b
      apply ContinuousLinearMap.ext
      intro u
      change (u.snd • (a • b),⟪a • b,u.fst⟫_ℝ) = a • (u.snd • b,⟪b,u.fst⟫_ℝ)
      rw [Prod.smul_mk,smul_comm u.snd a b,real_inner_smul_left]
      rfl }
  L.toContinuousLinearMap

private theorem exchange_read (b : Space) (u : SoundState) :
    longitudinalExchange b u = (u.snd • b,⟪b,u.fst⟫_ℝ) := rfl

private theorem exchange_norm_le (b : Space) : ‖longitudinalExchange b‖ ≤ ‖b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  rw [exchange_read]
  apply norm_prod_le_iff.mpr
  constructor
  · rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_snd_le u) (norm_nonneg _)
  · rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_fst_le u) (norm_nonneg _))

private theorem exchange_apply_inverse (c : ℝ) (m : Space) (u : SoundState) :
    longitudinalExchange ((c*‖m‖^2)⁻¹ • m) u = -phaseAcousticInverse c m u := by
  rw [exchange_read]
  apply Prod.ext
  · change u.snd • ((c*‖m‖^2)⁻¹ • m) = -((-u.snd / (c*‖m‖^2)) • m)
    simp [smul_smul,div_eq_mul_inv]
  · change ⟪(c*‖m‖^2)⁻¹ • m,u.fst⟫_ℝ = -(-⟪m,u.fst⟫_ℝ / (c*‖m‖^2))
    simp [real_inner_smul_left,div_eq_mul_inv,mul_comm]

/-- On each original slice, the coefficient cost is multiplied by the
norm of the same mixed derivative of the longitudinal remainder. -/
theorem inverseAcoustic_closed_word_cylinder {T : ℝ} (ht : 0 < T) {K : Set Space}
    (hK : IsCompact K) (X Y m : SpaceTime → Space) (c : SpaceTime → ℝ) (R : SoundProfile)
    (t : Icc (0:ℝ) T) (l : List SpaceTime) (j : ℕ)
    (w : Space → ℝ) (hw : Continuous w) (ν : Measure (Space × ℝ)) (H U D : List SpaceTime → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let b (z : SpaceTime) := (c z*‖m z‖^2)⁻¹ • m z
    let parts := derivativePartitions l
    let a (i : Fin parts.length) := (parts.get i).1
    let u (i : Fin parts.length) := (parts.get i).2
    let jet (i : Fin parts.length) := closedProfileAngleWord t (u i) j R
    let F (z : SpaceTime × ℝ) := -phaseAcousticInverse (c z.1) (m z.1) (R z)
    let out := closedProfileAngleWord t l j F
    ContinuousOn X S → ContinuousOn Y S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ c S →
    (∀ s ∈ I, ∀ x, X (s,Y (s,x)) = x) →
    (∀ s ∈ I, ∀ y ∈ K, c (s,X (s,y)) ≠ 0 ∧ m (s,X (s,y)) ≠ 0) →
    ContDiffOn ℝ ∞ R Ω → (∀ z ∈ Ω, Y z.1 ∉ K → R z=0) →
    (∀ i, 0 ≤ H (a i) ∧ ∀ x, Y (t,x) ∈ K → ‖orderedDerivativeWithin S (a i) b (t,x)‖ ≤ H (a i)) →
    (∀ i, (∀ y, ‖jet i y‖ ≤ U (u i)) ∧
      eLpNorm (fun y : Space × ℝ => w y.1 • jet i y) 2 ν ≤ ENNReal.ofReal (D (u i))) →
    (∀ y, ‖out y‖ ≤ ∑ i, H (a i)*U (u i)) ∧
    eLpNorm (fun y : Space × ℝ => w y.1 • out y) 2 ν ≤
      ∑ i, ENNReal.ofReal (H (a i))*ENNReal.ofReal (D (u i)) := by
  intro I S Ω b parts a u jet F out cX cY sm sc inv nz sR off coeff bounds
  obtain ⟨B,sB,near⟩ := exists_smooth_longitudinal_inverse_on_labels ht hK X Y m c cX sc sm inv nz
  let J := longitudinalExchange
  let A := J ∘ B
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  have point : EqOn F (fun e => A e.1 (R e)) Ω := by
    intro e he
    by_cases inside : Y e.1 ∈ K
    · have atPoint := (near e.1 he.1 inside).self_of_nhdsWithin he.1
      change -phaseAcousticInverse (c e.1) (m e.1) (R e) = J (B e.1) (R e)
      rw [atPoint]
      exact (exchange_apply_inverse _ _ _).symm
    · change -phaseAcousticInverse (c e.1) (m e.1) (R e) = A e.1 (R e)
      rw [off e he inside,map_zero]
      simp [phaseAcousticInverse]
  have words : out = closedProfileAngleWord t l j (fun e => A e.1 (R e)) := by
    funext y
    apply orderedDerivativeWithin_congr_eqOn _ l (show (t.val,y.1) ∈ S from ⟨t.property,mem_univ _⟩)
    exact fun z hz => orderedDerivativeWithin_congr_eqOn point _ (show (z,y.2) ∈ Ω from ⟨hz,mem_univ _⟩)
  have onK (i : Fin parts.length) (x : Space) (inside : Y (t,x) ∈ K) :
      ‖orderedDerivativeWithin S (a i) A (t,x)‖ ≤ H (a i) := by
    have hz : (t.val,x) ∈ S := ⟨t.property,mem_univ _⟩
    have eq := (orderedDerivativeWithin_eventuallyEq (near (t,x) hz inside) (a i)).self_of_nhdsWithin hz
    rw [show A = J ∘ B from rfl,orderedDerivativeWithin_map hs sB J (a i) hz]
    change ‖J (orderedDerivativeWithin S (a i) B (t,x))‖ ≤ _
    rw [eq]
    exact (exchange_norm_le _).trans ((coeff i).2 x inside)
  rw [words]
  exact closedProfileAngleWord_multiplier_on_labels ht hK.isClosed Y A R t l j w hw ν H U D
    cY (J.contDiff.comp_contDiffOn sB) sR off (fun i => ⟨(coeff i).1,onK i⟩) bounds

end ChaplyginBlowup.Acoustic
