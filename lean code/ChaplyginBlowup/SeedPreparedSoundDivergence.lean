import ChaplyginBlowup.SeedSoundDivergenceGevrey
import ChaplyginBlowup.SoundMeanPreparedGevreySlab
import ChaplyginBlowup.SeedPreparedSlowTimeBounds

/-! The two quadratic estimates use the same nonlinear Cauchy solution
as the base energy and prepared time derivative. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

set_option maxHeartbeats 16100000 in
theorem exists_preparedTrace_soundGradientDivergence (b : ℕ) {r M A : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hA : 0 < A) :
    ∃ C Q : ℝ, 0 < C ∧ 0 ≤ Q ∧
      ∀ {T μ : ℝ} (hT : 0 < T), 0 < μ → μ ≤ 1 →
        let I := Icc (0:ℝ) T
        ∀ (Z : List (Fin 3) → Trace T Cᵇ) (V D : List (Fin 3) → Trace T H),
          (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
            (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
          (∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) →
          (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume]
            fun x => soundPhysicalRHS l (fun j => Z j t x)) →
          (∀ l, ∃ F : I → Cᵇ,
            (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
            ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (F t) I t) →
          (∀ (t : I) N, gevreyPartialNorm b N r (fun l => V l t) ≤ M*μ ∧
            gevreyPartialNorm b N r (fun l => D l t) ≤ A*μ^2) →
          (∀ (t : I) x, 1+(Z [] t x).fst ∈ Icc ((2:ℝ)⁻¹) 2) →
          ∀ t : I, SpatialGevreyL2 (gradient (fun x => 1+(Z [] t x).fst)) (C*μ^2) Q ∧
            SpatialGevreyL2 (divergence (fun x => (Z [] t x).snd)) (C*μ^2) Q := by
  obtain ⟨C,Q,hC,hQ,hGrade⟩ := exists_seedSoundGradientDivergence_gevrey hM.le hA.le (inv_nonneg.mpr hr.le)
  obtain ⟨L,E,Cb,R,hL,hE,hCb,hR,hCoeff⟩ := exists_meanSoundSlab_of_preparedGevrey b hr hM hA
  refine ⟨C,Q,hC,hQ,?_⟩
  intro T μ hT hμ hμ₁ I Z V D hSpace hV hD hTime hGe hPos t
  obtain ⟨U,S,hU,hUt,hUG,hS₁,hS₂,hGrowth⟩ := hCoeff hT hμ Z V D hSpace hV hD hTime hGe
  let f (x : Space) := Z [] t x
  let d (x : Space) := U [] t x
  have hUs (l : List (Fin 3)) (x : Space) :=
    hasFDerivAt_soundTimeJet_spatial hT Z (fun j s => U j s) hSpace hUt l t x
  have hf : ContDiff ℝ ∞ f := soundSpatialJets_contDiff _ (fun l x => hSpace l t x) []
  have hd : ContDiff ℝ ∞ d := soundSpatialJets_contDiff _ hUs []
  have hZGe : SpatialGevreyL2 f (M*μ) r⁻¹ := by
    apply spatialGevreyL2_of_physicalWords b hr f (fun l => V l t) _ (fun N => (hGe t N).1)
    intro l
    exact (hV l t).trans (Eventually.of_forall fun x =>
      congrFun (soundSpatialJets_eq_orderedDerivative _ (fun j y => hSpace j t y) l) x)
  have hDGe : SpatialGevreyL2 d (A*μ^2) r⁻¹ := by
    apply spatialGevreyL2_of_physicalWords b hr d (fun l => D l t) _ (fun N => (hGe t N).2)
    intro l
    exact (hD l t).trans (Eventually.of_forall fun x => (hU l t x).symm.trans
      (congrFun (soundSpatialJets_eq_orderedDerivative _ hUs l) x))
  have hEq (x : Space) : d x = ∑ i : Fin 3, soundPrincipal (axis i) (soundRest+f x)
      (fderiv ℝ f x (axis i)) := by
    change U [] t x = _
    rw [hU,soundPhysicalRHS_nil]
    exact Finset.sum_congr rfl (fun i _ => by
      have he : fderiv ℝ f x (axis i) = Z [i] t x := by
        change fderiv ℝ (Z [] t : Space → AcousticFibre) x (axis i) = _
        rw [(hSpace [] t x).fderiv,soundSpatialDifferential_axis]
      rw [he])
  have hc : (fun x => (soundRest+f x).fst) = fun x => 1+(Z [] t x).fst := rfl
  have hv : (fun x => (soundRest+f x).snd) = fun x => (Z [] t x).snd := by
    funext x
    change (0:Space)+(Z [] t x).snd = _
    exact zero_add _
  have h := hGrade hμ.le hμ₁ hf hd hZGe hDGe (hPos t) hEq
  rw [hc,hv] at h
  exact h

set_option maxHeartbeats 11500000 in
theorem exists_actualSeedBase_soundGradientDivergence :
    ∃ τ₀ μ₀ C Q : ℝ, 0 < τ₀ ∧ 0 < μ₀ ∧ 0 < C ∧ 0 ≤ Q ∧
      ∀ X ≥ 2, ∀ {τ μ : ℝ} (hτ : 0 < τ), τ ≤ τ₀ →
        ∀ hμ : 0 < μ, μ ≤ μ₀ →
        let T := τ/μ
        ∃ w : Flow, SolvesOn w T ∧ w.v 0 = μ • seedBaseField X ∧ w.ρ 0 = (fun _ => 1) ∧
          ∀ t ∈ Icc 0 T, SpatialGevreyL2 (gradient (fun x => (w.ρ t x)⁻¹)) (C*μ^2) Q ∧
            SpatialGevreyL2 (divergence (w.v t)) (C*μ^2) Q := by
  obtain ⟨τ₀,m₀,r,M,A,B,hτ₀,hm₀,hr,hM,hA,hB,hBase⟩ := exists_seedBasePreparedSlowTimeBounds 5 (by decide)
  obtain ⟨C,Q,hC,hQ,hGrade⟩ := exists_preparedTrace_soundGradientDivergence 5 hr hM hA
  refine ⟨τ₀,min m₀ 1,C,Q,hτ₀,lt_min hm₀ zero_lt_one,hC,hQ,?_⟩
  intro X hX τ μ hτ hτ₀' hμ hμ₀ T
  have hT : 0 < T := div_pos hτ hμ
  obtain ⟨w,Z,V,D,hw,hv₀,hρ₀,_,_,_,hState,hSize,hV,hD,_,_,hZ,_,hTime,hGe⟩ :=
    hBase X hX τ μ hτ hτ₀' hμ (hμ₀.trans (min_le_left ..))
  refine ⟨w,hw,hv₀,hρ₀,?_⟩
  have hPos (t : Icc (0:ℝ) T) (x : Space) : 1+(Z [] t x).fst ∈ Icc ((2:ℝ)⁻¹) 2 := by
    rw [← (hState t x).2]
    have hb := (hSize t x).2
    have hp : 0 < w.ρ t x := (by norm_num : (0:ℝ) < 1/2).trans_le hb.1
    refine ⟨?_,?_⟩
    · simpa only [one_div] using one_div_le_one_div_of_le hp (hb.2.trans (by norm_num : (3:ℝ)/2 ≤ 2))
    · have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) hb.1
      norm_num [one_div] at hh ⊢
      exact hh
  intro t ht
  have h := hGrade hT hμ (hμ₀.trans (min_le_right ..)) Z V D hZ hV hD hTime hGe hPos ⟨t,ht⟩
  have hC' : (fun x => (w.ρ t x)⁻¹) = fun x => 1+(Z [] ⟨t,ht⟩ x).fst :=
    funext fun x => (hState ⟨t,ht⟩ x).2
  have hV' : w.v t = fun x => (Z [] ⟨t,ht⟩ x).snd := funext fun x => (hState ⟨t,ht⟩ x).1
  rw [hC',hV']
  exact h

end ChaplyginBlowup.Seed
