import ChaplyginBlowup.SoundMeanEnergy
import ChaplyginBlowup.SoundPhysicalSpatialJets
import ChaplyginBlowup.SpatialWeakOrderedProduct

/-! The mean equation uses the actual prepared sound flow as background.
The energy growth depends on the spatial derivative of that background. -/

noncomputable section

open Set Finset Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

set_option maxHeartbeats 12000000 in
theorem exists_meanSoundSlab_of_closedSoundJets {T C K L D : ℝ} (hT : 0 < T)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hL : 0 ≤ L) (hD : 0 ≤ D) :
    let I := Icc (0:ℝ) T
    ∀ (Z F : List (Fin 3) → I → Cᵇ),
      (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
      (∀ (l : List (Fin 3)) (t : I),
        HasDerivWithinAt (fun s => Z l (projIcc 0 T hT.le s)) (F l t) I t) →
      (∀ t x, ‖Z [] t x‖ ≤ C ∧ ‖F [] t x‖ ≤ L) →
      (∀ (i : Fin 3) t x, ‖Z [i] t x‖ ≤ K ∧ ‖F [i] t x‖ ≤ D) →
      let W (t : ℝ) (x : Space) := soundRest+Z [] (projIcc 0 T hT.le t) x
      ∃ S : SymmetricSlabCoefficients T AcousticFibre,
        (∀ t i x, S.principal t i x = soundPrincipal (axis i) (W t x)) ∧
        (∀ t (u : H), (S.lower t u : Space → AcousticFibre) =ᵐ[volume] fun x =>
          linearSoundLowerFromSpatialDerivative (fderiv ℝ (W t) x) (u x)) ∧
        S.energyGrowth = ((∑ i : Fin 3, ‖soundPrincipal (axis i)‖*‖axis i‖/2)+
          ‖linearSoundLowerFromSpatialDerivative‖)*(3*K) := by
  intro I Z F hSpace hTime hBounds hFirst W
  let c : ℝ≥0 := ⟨‖soundRest‖+C,add_nonneg (norm_nonneg _) hC⟩
  let k : ℝ≥0 := ⟨3*K,mul_nonneg (by norm_num) hK⟩
  let l : ℝ≥0 := ⟨L,hL⟩
  let d : ℝ≥0 := ⟨3*D,mul_nonneg (by norm_num) hD⟩
  have hSmooth (t : ℝ) : ContDiff ℝ ∞ (W t) :=
    contDiff_const.add (soundSpatialJets_contDiff _ (fun j x => hSpace j (projIcc 0 T hT.le t) x) [])
  have hDer (t : ℝ) (x : Space) : fderiv ℝ (W t) x =
      soundSpatialDifferential (fun i => Z [i] (projIcc 0 T hT.le t) x) :=
    ((hSpace [] (projIcc 0 T hT.le t) x).const_add soundRest).fderiv
  have hW (t : ℝ) (x : Space) : ‖W t x‖ ≤ c :=
    (norm_add_le _ _).trans (add_le_add (le_refl ‖soundRest‖) (hBounds (projIcc 0 T hT.le t) x).1)
  have hK₁ (t : ℝ) (x : Space) : ‖fderiv ℝ (W t) x‖ ≤ k := by
    change ‖fderiv ℝ (W t) x‖ ≤ 3*K
    apply (opNorm_le_sum_axis _).trans
    rw [hDer]
    simp only [soundSpatialDifferential_axis]
    exact (sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hFirst i (projIcc 0 T hT.le t) x).1)).trans_eq (by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat])
  have hLip (j : List (Fin 3)) (x : Space) {E : ℝ} (hE : ∀ t : I, ‖F j t x‖ ≤ E)
      (t : ℝ) (ht : t ∈ I) (s : ℝ) (hs : s ∈ I) :
      ‖Z j (projIcc 0 T hT.le t) x-Z j (projIcc 0 T hT.le s) x‖ ≤ E*dist t s := by
    let φ : Cᵇ →L[ℝ] AcousticFibre := BoundedContinuousFunction.evalCLM ℝ x
    let f (r : ℝ) := Z j (projIcc 0 T hT.le r) x
    let g (r : ℝ) := F j (projIcc 0 T hT.le r) x
    have hDf (r : ℝ) (hr : r ∈ I) : HasDerivWithinAt f (g r) I r := by
      rw [show g r = F j ⟨r,hr⟩ x by simp only [g,projIcc_of_mem hT.le hr]]
      exact φ.hasFDerivAt.comp_hasDerivWithinAt r (hTime j ⟨r,hr⟩)
    have hg (r : ℝ) (_ : r ∈ I) : ‖g r‖ ≤ E := hE (projIcc 0 T hT.le r)
    simpa only [f,dist_eq_norm] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDf hg (convex_Icc 0 T) hs ht
  have hL₁ (t : ℝ) (ht : t ∈ I) (s : ℝ) (hs : s ∈ I) (x : Space) :
      ‖W t x-W s x‖ ≤ l*dist t s := by
    unfold W
    rw [add_sub_add_left_eq_sub]
    exact hLip [] x (fun a => (hBounds a x).2) t ht s hs
  have hD₁ (t : ℝ) (ht : t ∈ I) (s : ℝ) (hs : s ∈ I) (x : Space) :
      ‖fderiv ℝ (W t) x-fderiv ℝ (W s) x‖ ≤ d*dist t s := by
    change ‖fderiv ℝ (W t) x-fderiv ℝ (W s) x‖ ≤ (3*D)*dist t s
    apply (opNorm_le_sum_axis _).trans
    simp only [hDer,sub_apply,soundSpatialDifferential_axis]
    exact (sum_le_sum (fun i (_ : i ∈ Finset.univ) => hLip [i] x (fun a => (hFirst i a x).2) t ht s hs)).trans_eq (by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      ring)
  let h₁ (t : ℝ) : ContDiff ℝ 1 (W t) := (hSmooth t).of_le (by simp)
  let S := meanSoundSlab W h₁ hW hK₁ hL₁ hD₁
  refine ⟨S,fun _ _ _ => rfl,?_,?_⟩
  · intro t u
    let B := linearSoundLowerFromSpatialDerivative
    have hMem : MemLp (fun x => B (fderiv ℝ (W t) x)) ∞ (volume : Measure Space) :=
      memLp_top_of_bound (B.continuous.comp ((h₁ t).continuous_fderiv one_ne_zero)).aestronglyMeasurable
        (‖B‖*(k:ℝ)) (Eventually.of_forall fun x => (B.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hK₁ t x) (norm_nonneg B)))
    have he : S.lower t = spatialCoefficientL2 hMem := rfl
    rw [he]
    exact spatialCoefficientL2_ae hMem u
  · change ((∑ i : Fin 3, ‖soundPrincipal (axis i)‖*(3*K)*‖axis i‖/2)+
      ‖linearSoundLowerFromSpatialDerivative‖*(3*K)) = _
    rw [add_mul,Finset.sum_mul]
    congr 1
    exact sum_congr rfl (fun i _ => by ring)

end ChaplyginBlowup.Acoustic
