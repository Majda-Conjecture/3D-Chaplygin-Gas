import ChaplyginBlowup.SeedMeanSlabMomentumInput
import ChaplyginBlowup.SeedMeanScalarMomentumGrades
import ChaplyginBlowup.SeedPreparedSoundDivergence

/-! The sharper scalar estimates apply to the same original
zero-Cauchy linearized solution as the energy estimates. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 28500000 in
theorem exists_seedMean_scalarGrades_on_preparedSlab_polynomial (b : ℕ)
    {r M A : ℝ} (hr : 0 < r) (hM : 0 < M) (hA : 0 < A) :
    ∃ P : ℝ, ∃ d : ℕ, 0 < P ∧ ∀ {x C₀ C₁ Cₛ Rₘ Rₛ : ℝ}, 1 ≤ x →
    0 ≤ C₀ → 0 ≤ C₁ → 0 ≤ Cₛ → 0 ≤ Rₘ → 0 ≤ Rₛ →
    C₀ ≤ x → C₁ ≤ x → Cₛ ≤ x → Rₘ ≤ x → Rₛ ≤ x →
    ∃ C Q : ℝ, 0 < C ∧ 1 ≤ Q ∧ C ≤ P*x^d ∧ Q ≤ P*x^d ∧ ∀ {T μ : ℝ} (hT : 0 < T), 0 < μ → μ ≤ 1 →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let E := soundFibreEquiv
      ∀ (Z : Word → Trace T Cᵇ) (V D : Word → Trace T H),
        (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
          (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
        (∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) →
        (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume]
          fun x => soundPhysicalRHS l (fun j => Z j t x)) →
        (∀ l, ∃ F : I → Cᵇ, (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
          ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (F t) I t) →
        (∀ (t : I) N, gevreyPartialNorm b N r (fun l => V l t) ≤ M*μ ∧
          gevreyPartialNorm b N r (fun l => D l t) ≤ A*μ^2) →
        ∀ (W L F : SpaceTime → SoundState),
          ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ L S → ContDiffOn ℝ ∞ F S →
          (∀ (t : I) x, E (W (t,x)) = soundRest+Z [] t x) →
          (∀ z ∈ S, (W z).snd ∈ Icc ((2:ℝ)⁻¹) 2) →
          EqOn (soundJetLinearizationWithin S W L) F S →
          (∀ (t : I), HasCompactSupport (fun x => (L (t,x)).snd)) →
          (∀ t : I, SpatialGevreyL2 (fun x => E (L (t,x))) (C₀*μ) Rₘ ∧
            SpatialGevreyL2 (fun x => fderivWithin ℝ (E ∘ L) S (t,x) (1,0)) (C₁*μ^2) Rₘ ∧
            SpatialGevreyL2 (fun x => E (F (t,x))) (Cₛ*μ^2) Rₛ) →
          ∀ t : I, SpatialGevreyL2 (gradient (fun x => (L (t,x)).snd)) (C*μ^2) Q ∧
            SpatialGevreySup (fun x => (L (t,x)).snd) (C*μ^2) Q := by
  obtain ⟨G,Rg,hG,hRg,hGrad⟩ := exists_preparedTrace_soundGradientDivergence b hr hM hA
  obtain ⟨B,_,_,Rb,hB,_,_,hRb,hCoeff⟩ := exists_meanSoundSlab_of_preparedGevrey b hr hM hA
  let P := WithLp.fstL 2 ℝ ℝ Space
  let Cb := 1+‖P‖*B
  have hCb : 0 ≤ Cb := by dsimp only [Cb]; positivity
  let L := 1+M+Cb+G+r⁻¹+Rb+Rg
  have hL₁ : 1 ≤ L := by dsimp only [L]; linarith only [hM.le,hCb,hG.le,inv_pos.mpr hr,hRb.le,hRg]
  obtain ⟨P₀,d,hP₀,hScalar₀⟩ := exists_seedMean_scalarGrades_of_momentum_polynomial
  refine ⟨P₀*L^d,d,mul_pos hP₀ (pow_pos (zero_lt_one.trans_le hL₁) _),?_⟩
  intro x C₀ C₁ Cₛ Rₘ Rₛ hx hC₀ hC₁ hCₛ hRₘ hRₛ h₀x h₁x hsx hmx hrx
  let y := L*x
  have hx₀ := zero_le_one.trans hx
  have hxy : x ≤ y := le_mul_of_one_le_left hx₀ hL₁
  have hLy : L ≤ y := le_mul_of_one_le_right (zero_le_one.trans hL₁) hx
  have hconst : M ≤ y ∧ Cb ≤ y ∧ G ≤ y ∧ r⁻¹ ≤ y ∧ Rb ≤ y ∧ Rg ≤ y := by
    dsimp only [L] at hLy
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [hLy,hM.le,hCb,hG.le,inv_pos.mpr hr,hRb.le,hRg]
  let R := max (max r⁻¹ (max Rₘ Rₛ)) (max Rb Rg)
  have hR : 0 ≤ R := hRₘ.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hrR : r⁻¹ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hmR : Rₘ ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hsR : Rₛ ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hbR : Rb ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hgR : Rg ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hMy,hCy₀,hGy,hry,hby,hgy⟩ := hconst
  have hRy : R ≤ y := max_le (max_le hry (max_le (hmx.trans hxy) (hrx.trans hxy))) (max_le hby hgy)
  obtain ⟨C,Q,hC,hQ,hCy,hQy,hScalar⟩ := hScalar₀ (hx.trans hxy) hM.le hC₀ hC₁ hCₛ
    hCb hG.le hR hMy (h₀x.trans hxy) (h₁x.trans hxy) (hsx.trans hxy) hCy₀ hGy hRy
  have hY : P₀*y^d = P₀*L^d*x^d := by dsimp only [y]; rw [mul_pow,mul_assoc]
  refine ⟨C,Q,hC,hQ,hCy.trans_eq hY,hQy.trans_eq hY,?_⟩
  intro T μ hT hμ hμ₁ I S E Z V D hSpace hV hD hTime hBase W L F hW hL hF hWZ hRange hEq hSupp hBud t
  let Z₀ (x : Space) := Z [] t x
  let U (x : Space) := E (L (t,x))
  let Dt (x : Space) := fderivWithin ℝ (E ∘ L) S (t,x) (1,0)
  let G₀ (x : Space) := E (F (t,x))
  let c (x : Space) := (soundRest+Z₀ x).fst
  have hWval : (fun x => E (W (t,x))) = fun x => soundRest+Z₀ x := funext (hWZ t)
  have hcRep (x : Space) : (W (t,x)).snd = c x := congrArg WithLp.fst (hWZ t x)
  have hcRange (x : Space) : c x ∈ Icc ((2:ℝ)⁻¹) 2 :=
    hcRep x ▸ hRange (t,x) ⟨t.property,mem_univ x⟩
  have hUSmooth {u : SpaceTime → AcousticFibre} (hu : ContDiffOn ℝ ∞ u S) : ContDiff ℝ ∞ (fun x => u (t,x)) :=
    contDiffOn_univ.mp (hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hZ₀ : ContDiff ℝ ∞ Z₀ := soundSpatialJets_contDiff _ (fun l x => hSpace l t x) []
  have hU₀ : ContDiff ℝ ∞ U :=
    hUSmooth (u := E ∘ L) (E.contDiff.comp_contDiffOn hL)
  have hD₀ : ContDiff ℝ ∞ Dt := hUSmooth
    (u := fun z => fderivWithin ℝ (E ∘ L) S z (1,0))
    (((E.contDiff.comp_contDiffOn hL).fderivWithin ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)
      (m := ∞) (by simp)).clm_apply contDiffOn_const)
  have hG₀ : ContDiff ℝ ∞ G₀ :=
    hUSmooth (u := E ∘ F) (E.contDiff.comp_contDiffOn hF)
  have hZL : SpatialGevreyL2 Z₀ (M*μ) R := by
    apply spatialGevreyL2_mono (by positivity) (inv_nonneg.mpr hr.le) le_rfl hrR
    refine spatialGevreyL2_of_physicalWords b hr Z₀ (fun l => V l t) ?_ (fun N => (hBase t N).1)
    intro l
    exact (hV l t).trans (Eventually.of_forall
      (congrFun (soundSpatialJets_eq_orderedDerivative _ (fun j x => hSpace j t x) l)))
  obtain ⟨_,_,_,_,hSup,_,_,_⟩ := hCoeff hT hμ Z V D hSpace hV hD hTime hBase
  have hP₀ : SpatialGevreySup (P ∘ Z₀) (‖P‖*(B*μ)) Rb := (hSup t).1.postcomp hZ₀ P
  have hc₀ : SpatialGevreySup c Cb R := by
    have hh := hP₀.add_const (P.contDiff.comp hZ₀) hRb.le (1:ℝ)
    change SpatialGevreySup c (‖(1:ℝ)‖+‖P‖*(B*μ)) Rb at hh
    apply spatialGevreySup_mono (by positivity) hRb.le _ hbR hh
    rw [norm_one,show ‖P‖*(B*μ) = (‖P‖*B)*μ by ring]
    exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hμ₁)
  have hPos (t : I) (x : Space) : 1+(Z [] t x).fst ∈ Icc ((2:ℝ)⁻¹) 2 := by
    have he : (W (t,x)).snd = 1+(Z [] t x).fst := congrArg WithLp.fst (hWZ t x)
    exact he ▸ hRange (t,x) ⟨t.property,mem_univ x⟩
  have hCG := (hGrad hT hμ hμ₁ Z V D hSpace hV hD hTime hBase hPos t).1
  have hCG' : SpatialGevreyL2 (gradient c) (G*μ^2) R :=
    spatialGevreyL2_mono (by positivity) hRg le_rfl hgR hCG
  have hMom (x : Space) : Dt x = (∑ i, soundPrincipal (axis i) (soundRest+Z₀ x) (fderiv ℝ U x (axis i)))+
      linearSoundLowerFromSpatialDerivative (fderiv ℝ (fun x => soundRest+Z₀ x) x) (U x)+G₀ x := by
    have h := soundMean_momentumInput_of_slabLinearization hT (hW.differentiableOn (by simp))
      (hL.differentiableOn (by simp)) hEq (t,x) ⟨t.property,mem_univ x⟩
    change Dt x = (∑ i, soundPrincipal (axis i) (E (W (t,x))) (fderiv ℝ U x (axis i)))+
      linearSoundLowerFromSpatialDerivative (fderiv ℝ (fun x => E (W (t,x))) x) (U x)+G₀ x at h
    rw [hWZ t x,hWval] at h
    exact h
  obtain ⟨hUL,hDL,hGL⟩ := hBud t
  exact hScalar hμ.le hμ₁ Z₀ U Dt G₀ hZ₀ hU₀ hD₀ hG₀ hZL
    (spatialGevreyL2_mono (by positivity) hRₘ le_rfl hmR hUL)
    (spatialGevreyL2_mono (by positivity) hRₘ le_rfl hmR hDL)
    (spatialGevreyL2_mono (by positivity) hRₛ le_rfl hsR hGL)
    hcRange (hSupp t) hc₀ hCG' hMom

theorem exists_seedMean_scalarGrades_on_preparedSlab (b : ℕ)
    {r M A C₀ C₁ Cₛ Rₘ Rₛ : ℝ} (hr : 0 < r) (hM : 0 < M) (hA : 0 < A)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCₛ : 0 ≤ Cₛ) (hRₘ : 0 ≤ Rₘ) (hRₛ : 0 ≤ Rₛ) :
    ∃ C Q : ℝ, 0 < C ∧ 1 ≤ Q ∧ ∀ {T μ : ℝ} (hT : 0 < T), 0 < μ → μ ≤ 1 →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let E := soundFibreEquiv
      ∀ (Z : Word → Trace T Cᵇ) (V D : Word → Trace T H),
        (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
          (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
        (∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) →
        (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume]
          fun x => soundPhysicalRHS l (fun j => Z j t x)) →
        (∀ l, ∃ F : I → Cᵇ, (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
          ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (F t) I t) →
        (∀ (t : I) N, gevreyPartialNorm b N r (fun l => V l t) ≤ M*μ ∧
          gevreyPartialNorm b N r (fun l => D l t) ≤ A*μ^2) →
        ∀ (W L F : SpaceTime → SoundState),
          ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ L S → ContDiffOn ℝ ∞ F S →
          (∀ (t : I) x, E (W (t,x)) = soundRest+Z [] t x) →
          (∀ z ∈ S, (W z).snd ∈ Icc ((2:ℝ)⁻¹) 2) →
          EqOn (soundJetLinearizationWithin S W L) F S →
          (∀ (t : I), HasCompactSupport (fun x => (L (t,x)).snd)) →
          (∀ t : I, SpatialGevreyL2 (fun x => E (L (t,x))) (C₀*μ) Rₘ ∧
            SpatialGevreyL2 (fun x => fderivWithin ℝ (E ∘ L) S (t,x) (1,0)) (C₁*μ^2) Rₘ ∧
            SpatialGevreyL2 (fun x => E (F (t,x))) (Cₛ*μ^2) Rₛ) →
          ∀ t : I, SpatialGevreyL2 (gradient (fun x => (L (t,x)).snd)) (C*μ^2) Q ∧
            SpatialGevreySup (fun x => (L (t,x)).snd) (C*μ^2) Q := by
  obtain ⟨_,_,_,h⟩ := exists_seedMean_scalarGrades_on_preparedSlab_polynomial b hr hM hA
  obtain ⟨C,Q,hC,hQ,_,_,hResult⟩ := h (x := 1+C₀+C₁+Cₛ+Rₘ+Rₛ) (by linarith)
    hC₀ hC₁ hCₛ hRₘ hRₛ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  exact ⟨C,Q,hC,hQ,hResult⟩

end ChaplyginBlowup.Seed
