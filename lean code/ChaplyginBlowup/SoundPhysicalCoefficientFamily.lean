import ChaplyginBlowup.WeightedSoundActualCoefficientTime
import ChaplyginBlowup.SpatialMultiplierWeakAndTimePaths

/-! Build the actual acoustic flux and lower multipliers and their first
time rates from the same physical background. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- The three flux columns and the common lower coefficient of the original
weighted linearization. -/
def soundPhysicalConservativeCoefficient (g : Space → Space)
    (c : Space → ℝ) (v : Space → Space) (i : Option (Fin 3)) (x : Space) :
    AcousticFibre →L[ℝ] AcousticFibre :=
  match i with
  | none => weightedSoundConservativeLower (g x) (energyPairMap (c x,v x)) (fderiv ℝ c x) (fderiv ℝ v x)
  | some j => soundPrincipal (axis j) (energyPairMap (c x,v x))

set_option maxHeartbeats 17000000 in
theorem soundPhysicalConservativeCoefficient_spatial_path
    {T : ℝ} (a : ℝ) {R : ℝ} (hR : 0 < R)
    (c : Icc (0:ℝ) T → Space → ℝ) (v : Icc (0:ℝ) T → Space → Space)
    (hc : ∀ t, ContDiff ℝ ∞ (c t)) (hv : ∀ t, ContDiff ℝ ∞ (v t))
    (hcW : ∀ m, HasContinuousBoundedSpatialDerivativesTo m c)
    (hvW : ∀ m, HasContinuousBoundedSpatialDerivativesTo m v)
    (i : Option (Fin 3)) (m : ℕ) :
    let A (t : Icc (0:ℝ) T) := soundPhysicalConservativeCoefficient (conjugatingLogGradient a R) (c t) (v t) i
    (∀ t, ContDiff ℝ ∞ (A t)) ∧ HasContinuousBoundedSpatialDerivativesTo m A := by
  intro A
  let I := Icc (0:ℝ) T
  let Z (t : I) (x : Space) := energyPairMap (c t x,v t x)
  let S := energyPairMap.comp (inl ℝ ℝ Space)
  let V := energyPairMap.comp (inr ℝ ℝ Space)
  have hS (t : I) : ContDiff ℝ ∞ (fun x => S (c t x)) := S.contDiff.comp (hc t)
  have hV (t : I) : ContDiff ℝ ∞ (fun x => V (v t x)) := V.contDiff.comp (hv t)
  have hZ (t : I) : ContDiff ℝ ∞ (Z t) := energyPairMap.contDiff.comp ((hc t).prodMk (hv t))
  have hZ₀ : (fun (t : I) x => S (c t x)+V (v t x)) = Z := by
    funext t x
    change energyPairMap (c t x,0)+energyPairMap (0,v t x) = energyPairMap (c t x,v t x)
    rw [← map_add]
    congr 1
    simp only [Prod.mk_add_mk,add_zero,zero_add]
  have hZW := ((hcW m).map S hc).add ((hvW m).map V hv) hS hV
  rw [hZ₀] at hZW
  cases i with
  | none =>
    obtain ⟨b,hb,_⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a hR
    exact weightedSoundConservativeLower_spatial_paths (conjugatingLogGradient a R)
      (conjugatingLogGradient_contDiff a hR) (fun w _ => ⟨b w,hb w⟩) Z
      (fun t => fderiv ℝ (c t)) (fun t => fderiv ℝ (v t)) hZ
      (fun t => (hc t).fderiv_right (by simp)) (fun t => (hv t).fderiv_right (by simp))
      hZW ((hcW (m+1)).fderiv hc) ((hvW (m+1)).fderiv hv)
  | some j =>
    exact ⟨fun t => (soundPrincipal (axis j)).contDiff.comp (hZ t), hZW.map (soundPrincipal (axis j)) hZ⟩

set_option maxHeartbeats 24000000 in
theorem exists_soundPhysicalConservativeMultipliers {T : ℝ} (hT : 0 < T)
    (a : ℝ) {R : ℝ} (hR : 0 < R)
    (c c₁ : Icc (0:ℝ) T → Space → ℝ) (v v₁ : Icc (0:ℝ) T → Space → Space)
    (hc : ∀ t, ContDiff ℝ ∞ (c t)) (hv : ∀ t, ContDiff ℝ ∞ (v t))
    (hc₁ : ∀ t, ContDiff ℝ ∞ (c₁ t)) (hv₁ : ∀ t, ContDiff ℝ ∞ (v₁ t))
    (hcW : ∀ m, HasContinuousBoundedSpatialDerivativesTo m c)
    (hvW : ∀ m, HasContinuousBoundedSpatialDerivativesTo m v)
    (hcW₁ : ∀ m, HasContinuousBoundedSpatialDerivativesTo m c₁)
    (hvW₁ : ∀ m, HasContinuousBoundedSpatialDerivativesTo m v₁)
    (hCt : ∀ w (t : Icc (0:ℝ) T) x, HasDerivWithinAt
      (fun s => orderedDerivative w (c (projIcc 0 T hT.le s)) x) (orderedDerivative w (c₁ t) x) (Icc 0 T) t)
    (hVt : ∀ w (t : Icc (0:ℝ) T) x, HasDerivWithinAt
      (fun s => orderedDerivative w (v (projIcc 0 T hT.le s)) x) (orderedDerivative w (v₁ t) x) (Icc 0 T) t) :
    let C (i : Option (Fin 3)) (t : Icc (0:ℝ) T) :=
      soundPhysicalConservativeCoefficient (conjugatingLogGradient a R) (c t) (v t) i
    let C₁ (i : Option (Fin 3)) (t : Icc (0:ℝ) T) :=
      soundPhysicalConservativeCoefficient (conjugatingLogGradient a R) (c₁ t) (v₁ t) i
    ∃ (M M₁ : Option (Fin 3) → List Space → Trace T (EnergySpace →L[ℝ] EnergySpace)),
      (∀ i w t u, (M i w t u : Space → AcousticFibre) =ᵐ[volume]
        fun x => orderedDerivative w (C i t) x (u x)) ∧
      (∀ i w t u, (M₁ i w t u : Space → AcousticFibre) =ᵐ[volume]
        fun x => orderedDerivative w (C₁ i t) x (u x)) ∧
      (∀ i w (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (M i w)) (M₁ i w t) (Icc 0 T) t) ∧
      (∀ i w e (t : Icc (0:ℝ) T) {u w' : EnergySpace}, IsSpatialWeakDerivative e u w' →
        IsSpatialWeakDerivative e (M i w t u) (M i w t w'+M i (e::w) t u)) ∧
      ∀ i w e (t : Icc (0:ℝ) T) {u w' : EnergySpace}, IsSpatialWeakDerivative e u w' →
        IsSpatialWeakDerivative e (M₁ i w t u) (M₁ i w t w'+M₁ i (e::w) t u) := by
  intro C C₁
  let I := Icc (0:ℝ) T
  let Cext (s : ℝ) := c (projIcc 0 T hT.le s)
  let Vext (s : ℝ) := v (projIcc 0 T hT.le s)
  have hCf (i : Option (Fin 3)) (m : ℕ) := soundPhysicalConservativeCoefficient_spatial_path a hR c v hc hv hcW hvW i m
  have hCf₁ (i : Option (Fin 3)) (m : ℕ) := soundPhysicalConservativeCoefficient_spatial_path a hR c₁ v₁
    hc₁ hv₁ hcW₁ hvW₁ i m
  have hD (i : Option (Fin 3)) (w : List Space) (t : I) (x : Space) :
      HasDerivWithinAt (fun s => orderedDerivative w (C i (projIcc 0 T hT.le s)) x)
        (orderedDerivative w (C₁ i t) x) I t := by
    cases i with
    | none =>
      exact weightedSoundActualLower_ordered_hasDerivWithinAt t.property x (conjugatingLogGradient a R)
        (conjugatingLogGradient_contDiff a hR) Cext Vext (c₁ t) (v₁ t)
        (fun s _ => hc (projIcc 0 T hT.le s)) (fun s _ => hv (projIcc 0 T hT.le s))
        (hc₁ t) (hv₁ t) (fun w => hCt w t x) (fun w => hVt w t x) w
    | some j =>
      exact orderedDerivative_clm_apply_fixed_hasDerivWithinAt t.property x
        (fun _ => (soundPrincipal (axis j)).comp energyPairMap)
        (fun s y => (Cext s y,Vext s y)) (fun y => (c₁ t y,v₁ t y)) contDiff_const
        (fun s _ => (hc (projIcc 0 T hT.le s)).prodMk (hv (projIcc 0 T hT.le s)))
        ((hc₁ t).prodMk (hv₁ t)) (fun w => orderedDerivative_prodMk_hasDerivWithinAt t.property x
          Cext (c₁ t) Vext (v₁ t) (fun s _ => hc (projIcc 0 T hT.le s)) (hc₁ t)
          (fun s _ => hv (projIcc 0 T hT.le s)) (hv₁ t) w (hCt w t x) (hVt w t x)) w
  choose M M₁ hM hM₁ hMt hWeak hWeak₁ using fun i =>
    exists_spatialMultiplierTrace_with_timeDerivative hT (C i) (C₁ i)
      (hCf i 0).1 (hCf₁ i 0).1 (fun m => (hCf i m).2) (fun m => (hCf₁ i m).2) (hD i)
  exact ⟨M,M₁,hM,hM₁,hMt,hWeak,hWeak₁⟩

end ChaplyginBlowup.Acoustic
