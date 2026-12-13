import ChaplyginBlowup.SymmetricSlabCoefficients
import ChaplyginBlowup.SpatialL2MultiplierTrace

/-! Use the physical coefficient jets, viewed as continuous bounded
spatial fields, in the existing symmetric Gevrey evolution. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff BoundedContinuousFunction ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "H" => HilbertSpatialL2 E
local notation "Mᵇ" => (Space →ᵇ (E →L[ℝ] E))
local notation "Op" => (H →L[ℝ] H)

set_option maxHeartbeats 10900000 in
theorem exists_symmetricSlab_of_coefficientTraces {T : ℝ} (hT : 0 ≤ T)
    (P : Fin 3 → List Space → Trace T Mᵇ) (Q : List Space → Trace T Mᵇ)
    (hPs : ∀ i t, ContDiff ℝ ∞ (P i [] t : Space → E →L[ℝ] E))
    (hQs : ∀ t, ContDiff ℝ ∞ (Q [] t : Space → E →L[ℝ] E))
    (hP : ∀ i l t x, P i l t x = orderedDerivative l (P i [] t) x)
    (hQ : ∀ l t x, Q l t x = orderedDerivative l (Q [] t) x)
    (hSym : ∀ i t x u v, inner ℝ u (P i [] t x v) = inner ℝ (P i [] t x u) v)
    (p d : Fin 3 → ℝ) (b : ℝ) (hd : ∀ i, 0 ≤ d i) (hb : 0 ≤ b)
    (hp : ∀ i t, ‖P i [] t‖ ≤ p i) (hd' : ∀ i t x, ‖fderiv ℝ (P i [] t : Space → E →L[ℝ] E) x‖ ≤ d i)
    (hb' : ∀ t, ‖Q [] t‖ ≤ b) :
    ∃ (S : SymmetricSlabCoefficients T E) (A : ℝ → Fin 3 → List Space → Op)
      (B : ℝ → List Space → Op),
      S.energyGrowth = (∑ i : Fin 3, d i*‖axis i‖/2)+b ∧
      (∀ t i x, S.principal t i x = P i [] (projIcc 0 T hT t) x) ∧
      (∀ t i, A t i [] = S.principalOperator t i) ∧ (∀ t, B t [] = S.lower t) ∧
      (∀ t i l, ‖A t i l‖ ≤ ‖P i l (projIcc 0 T hT t)‖) ∧
      (∀ t l, ‖B t l‖ ≤ ‖Q l (projIcc 0 T hT t)‖) ∧
      (∀ t i l {u v : H} e, IsSpatialWeakDerivative e u v →
        IsSpatialWeakDerivative e (A t i l u) (A t i l v+A t i (e::l) u)) ∧
      (∀ t l {u v : H} e, IsSpatialWeakDerivative e u v →
        IsSpatialWeakDerivative e (B t l u) (B t l v+B t (e::l) u)) ∧
      (∀ t i l (u : H), (A t i l u : Space → E) =ᵐ[volume]
        fun x => P i l (projIcc 0 T hT t) x (u x)) ∧
      (∀ t l (u : H), (B t l u : Space → E) =ᵐ[volume]
        fun x => Q l (projIcc 0 T hT t) x (u x)) := by
  let A (t : ℝ) (i : Fin 3) (l : List Space) := spatialL2MultiplierTrace (P i l) (projIcc 0 T hT t)
  let B (t : ℝ) (l : List Space) := spatialL2MultiplierTrace (Q l) (projIcc 0 T hT t)
  let hMp (t : ℝ) (i : Fin 3) := (P i [] (projIcc 0 T hT t)).memLp_top (μ := volume)
  have hA₀ (t : ℝ) (i : Fin 3) : A t i [] = spatialCoefficientL2 (hMp t i) :=
    boundedSpatialL2Multiplier_eq _ (hMp t i) (fun _ => rfl)
  let S : SymmetricSlabCoefficients T E :=
    { principal := fun t i x => P i [] (projIcc 0 T hT t) x
      principalMemLp := hMp
      principalContinuous := fun i => by
        have hc : ContinuousOn (fun t => A t i []) (Icc 0 T) :=
          ((spatialL2MultiplierTrace (P i [])).continuous.comp continuous_projIcc).continuousOn
        exact hc.congr (fun t _ => (hA₀ t i).symm)
      principalSpatial := fun t _ i => (hPs i (projIcc 0 T hT t)).of_le (by simp)
      principalSymmetric := fun t _ i => hSym i (projIcc 0 T hT t)
      principalBound := p
      principalNorm := fun t _ i => (congrArg norm (hA₀ t i).symm).trans_le
        ((spatialL2MultiplierTrace_norm_le (P i []) _).trans (hp i _))
      derivativeBound := d
      derivativeBoundNonneg := hd
      principalDerivativeNorm := fun t _ i => hd' i (projIcc 0 T hT t)
      lower := fun t => B t []
      lowerContinuous := ((spatialL2MultiplierTrace (Q [])).continuous.comp continuous_projIcc).continuousOn
      lowerBound := b
      lowerBoundNonneg := hb
      lowerNorm := fun t _ => (spatialL2MultiplierTrace_norm_le (Q []) _).trans (hb' _) }
  refine ⟨S,A,B,rfl,fun _ _ _ => rfl,hA₀,fun _ => rfl,
    fun _ _ _ => spatialL2MultiplierTrace_norm_le _ _,fun _ _ => spatialL2MultiplierTrace_norm_le _ _,
    ?_,?_,?_,?_⟩
  · intro t i l u v e huv
    let s := projIcc 0 T hT t
    exact huv.spatialL2MultiplierTrace (P i) s (hPs i s) (fun l x => hP i l s x) l
  · intro t l u v e huv
    let s := projIcc 0 T hT t
    exact huv.spatialL2MultiplierTrace Q s (hQs s) (fun l x => hQ l s x) l
  · intro t i l u
    exact boundedSpatialL2Multiplier_ae (P i l (projIcc 0 T hT t)) u
  · intro t l u
    exact boundedSpatialL2Multiplier_ae (Q l (projIcc 0 T hT t)) u

end ChaplyginBlowup
