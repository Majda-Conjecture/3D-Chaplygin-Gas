import ChaplyginBlowup.AcousticFiniteScalarSourceSplit
import ChaplyginBlowup.AcousticFeedbackCommutatorWord

/-! Read the time budget of the exact scalar source from the same
kinetic trace and the full physical feedback commutator. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem weightedKineticScalarFeedback_contDiff_slice {a R : ℝ}
    {c γ : SpaceTime → ℝ} {v : SpaceTime → Space} {t : ℝ}
    (hQ : ContDiff ℝ ∞ (fun x => weightedKineticScalarFeedback a R c 0 v (t,x)))
    (hγ : ContDiff ℝ ∞ (fun x => γ (t,x))) :
    ContDiff ℝ ∞ (fun x => weightedKineticScalarFeedback a R c γ v (t,x)) := by
  have he : (fun x => weightedKineticScalarFeedback a R c γ v (t,x)) =
      (fun x => weightedKineticScalarFeedback a R c 0 v (t,x))+fun x => scalarGammaFeedbackMap (γ (t,x)) :=
    funext fun x => weightedKineticScalarFeedback_eq_weight_add_gamma a R c γ v (t,x)
  rw [he]
  exact hQ.add (scalarGammaFeedbackMap.contDiff.comp hγ)

set_option maxHeartbeats 21000000 in
/-- Identify the two scalar remainders in the differentiated original
equation with the scalar component of the actual full commutator. The
result is the source readout used in the energy inequality. -/
theorem exists_scalarRemainder_timeReadout_of_finiteSource {T a R : ℝ}
    (hT : 0 ≤ T) {c γ : SpaceTime → ℝ} {v : SpaceTime → Space}
    (U : List Space → Trace T EnergySpace) (V : List Space → Variables ℝ)
    (w : List (Fin 3)) (N : List Space → Trace T (EnergySpace →L[ℝ] EnergySpace))
    (X : List Space → TimeL2 T (HilbertSpatialL2 ℝ)) (G : List Space → SpaceTime → ℝ)
    (g : TimeL2 T ℝ) :
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let l := w.map axis
    let Q (s : I) (x : Space) := weightedKineticScalarFeedback a R c γ v (s,x)
    let Q₀ (s : I) (x : Space) := weightedKineticScalarFeedback a R c 0 v (s,x)
    let A (s : I) (x : Space) := scalarGammaFeedbackMap (γ (s,x))
    let W (s : I) (j : List Space) := U j s
    let B (s : I) := acousticFeedbackCommutatorWord (Q s) (W s) w
    (∀ s, ContDiff ℝ ∞ (Q₀ s)) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => γ (s,x))) →
    (∀ j, j.length ≤ w.length → ∀ s u,
      (N j s u : Space → AcousticFibre) =ᵐ[volume] fun x => orderedDerivative j (Q₀ s) x (u x)) →
    (∀ s : I, (fun x => (V l).kineticPair (s,x)) =ᵐ[volume] U l s) →
    (∀ᵐ t ∂τ, let s := projIcc 0 T hT t
      let C := spatialWeakCommutator (fun j => N j s) (W s) l
      let E := acousticFeedbackCommutatorWord (A s) (W s) w
      ∀ᵐ x ∂(volume : Measure Space),
        G l (t,x) = X l t x+
          weightedScalarOperator a R c γ v (t,x) ((W s l x).fst,(W s l x).snd)+((C x).fst+(E x).fst)) →
    (∀ s, MemLp (B s) 2 (volume : Measure Space)) →
    (∀ᵐ t ∂τ, lpNorm (B (projIcc 0 T hT t)) 2 volume ≤ ‖g t‖) →
    ∃ S : ℝ → HilbertSpatialL2 ℝ,
      (∀ᵐ t ∂τ, ‖S t‖ ≤ ‖g t‖) ∧
      ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
        G l (t,x) = X l t x+
          weightedScalarOperator a R c γ v (t,x) ((V l).p (t,x),(V l).q (t,x))+S t x := by
  intro I τ l Q Q₀ A W B hQ₀ hγ hN hV hG hB hb
  let p := projIcc 0 T hT
  let fst := WithLp.fstL 2 ℝ ℝ Space
  let D (s : I) (x : Space) := (B s x).fst
  have hD (s : I) : MemLp (D s) 2 (volume : Measure Space) := fst.comp_memLp' (hB s)
  let S (t : ℝ) := (hD (p t)).toLp (D (p t))
  have hS (t : ℝ) : (S t : Space → ℝ) =ᵐ[volume] D (p t) := (hD (p t)).coeFn_toLp
  refine ⟨S,?_,?_⟩
  · filter_upwards [hb] with t ht
    have hn : lpNorm (D (p t)) 2 volume ≤ lpNorm (B (p t)) 2 volume := by
      have hd := lpNorm_mono_real (hB (p t)).norm
        (fun x => WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) (B (p t) x))
      rwa [lpNorm_norm (hB (p t)).1] at hd
    rw [Lp.norm_def,eLpNorm_congr_ae (hS t),toReal_eLpNorm (hD (p t)).1]
    exact hn.trans ht
  · have hTime : ∀ᵐ t ∂τ, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hG,hTime] with t ht hi
    let s := p t
    let C := spatialWeakCommutator (fun j => N j s) (W s) l
    have hs : (s:ℝ) = t := congrArg Subtype.val (projIcc_of_mem hT (Ioc_subset_Icc_self hi))
    have he₀ := acousticFeedbackCommutatorWord_ae_of_multiplier (Q₀ s) (fun j => N j s) (W s) w
      (fun j hj => hN j hj s)
    have hQ : Q s = Q₀ s+A s := funext fun x =>
      weightedKineticScalarFeedback_eq_weight_add_gamma a R c γ v (s,x)
    have he : B s = acousticFeedbackCommutatorWord (Q₀ s) (W s) w+
        acousticFeedbackCommutatorWord (A s) (W s) w := by
      have hA : ContDiff ℝ ∞ (A s) := scalarGammaFeedbackMap.contDiff.comp (hγ s)
      change acousticFeedbackCommutatorWord (Q s) (W s) w = _
      rw [hQ]
      exact acousticFeedbackCommutatorWord_add (hQ₀ s) hA (W s) w
    filter_upwards [ht,hS t,hV s,he₀] with x hx hSx hVx hC
    change S t x = (B s x).fst at hSx
    change (V l).kineticPair (s,x) = W s l x at hVx
    change C x = acousticFeedbackCommutatorWord (Q₀ s) (W s) w x at hC
    have hPair : ((W s l x).fst,(W s l x).snd) = ((V l).p (t,x),(V l).q (t,x)) := by
      rw [← hVx]
      change ((V l).p (s,x),(V l).q (s,x)) = _
      rw [hs]
    rw [hx,hPair,hSx,he,hC]
    rfl

end ChaplyginBlowup.Acoustic
