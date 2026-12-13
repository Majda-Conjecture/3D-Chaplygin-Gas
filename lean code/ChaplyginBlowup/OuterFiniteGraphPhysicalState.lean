import ChaplyginBlowup.ScaledSoundCorrectionFiniteCarleman
import ChaplyginBlowup.OuterCorrectedSlabPhysicalBounds

/-! Recover the physical decay and initial jets directly from the finite
Carleman base and the weighted *difference* of the same chosen fields. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Newton Sobolev

set_option synthInstance.maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 18000000 in
theorem corrected_slab_fields_of_finite_carleman_base {T a R G freq : ℝ}
    (hT : 0 < T) (hf : 0 < freq) (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (b : ℕ)
    (base : ScaledSoundCorrectionSpace hT.le hf b) :
    let P (n : ℕ) : ScaledSoundCorrectionSpace hT.le hf (b+n) →L[ℝ] ScaledSoundCorrectionSpace hT.le hf b :=
      lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b n)
    let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b
    carlemanOrderNorm G freq P base ≠ ⊤ →
    ∀ (u₀ u : Icc (0:ℝ) T → Space → AcousticFibre) (Y : List Space → Trace T EnergySpace),
    (∀ t, Continuous (u t)) →
    (∀ t, (W base t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • u₀ t x) →
    (∀ t, (Y [] t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • (u t x-u₀ t x)) →
    (∀ k t, HasSpatialWeakDerivativesTo k (fun l => Y l t)) →
    let flow : Flow := ⟨fun t x => (u (projIcc 0 T hT.le t) x).snd,
      fun t x => ((u (projIcc 0 T hT.le t) x).fst+1)⁻¹⟩
    (∃ M : ℝ, ∀ (t : Icc (0:ℝ) T) x,
      conjugatingWeight a R x*(‖flow.v t x‖+‖(flow.ρ t x)⁻¹-1‖) ≤ M) ∧
    ∀ (t : Icc (0:ℝ) T) (l : List (Fin 3)),
      MemLp (orderedDerivative (l.map axis) (flow.v t)) 2 volume ∧
      MemLp (orderedDerivative (l.map axis) (fun x => (flow.ρ t x)⁻¹-1)) 2 volume := by
  intro P W finite u₀ u Y hu hRep hDiff hDer flow
  obtain ⟨B,hBase,hB,_⟩ := exists_allOrderTimeLayers_of_finiteCorrectionCarlemanNorm
    (radius := G) hT hf b base finite
  let total (l : List Space) := B 0 l+Y l
  have weak (k : ℕ) (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo k (fun l => total l t) :=
    fun l e hl => (hB 0 k t l e hl).add (hDer k t l e hl)
  have rep (t : Icc (0:ℝ) T) : (total [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • u t x := by
    have baseRep : (B 0 [] t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • u₀ t x := by
      rw [hBase]
      exact hRep t
    filter_upwards [Lp.coeFn_add (B 0 [] t) (Y [] t),baseRep,hDiff t] with x hAdd hOld hNew
    change (B 0 [] t+Y [] t) x = _
    rw [hAdd,Pi.add_apply,hOld,hNew,smul_sub]
    abel
  obtain ⟨⟨M,bound⟩,jets⟩ := corrected_slab_fields_of_weighted_trace hT.le ha ha' hR total u weak hu rep
  have vel (t : Icc (0:ℝ) T) : flow.v t = fun x => (u t x).snd := by
    change (fun x => (u (projIcc 0 T hT.le (t:ℝ)) x).snd) = _
    rw [projIcc_of_mem hT.le t.property]
  have sound (t : Icc (0:ℝ) T) : (fun x => (flow.ρ t x)⁻¹-1) = fun x => (u t x).fst := by
    funext x
    change (((u (projIcc 0 T hT.le (t:ℝ)) x).fst+1)⁻¹)⁻¹-1 = _
    rw [projIcc_of_mem hT.le t.property,inv_inv,add_sub_cancel_right]
  refine ⟨⟨M,?_⟩,?_⟩
  · intro t x
    exact (congrArg₂ (fun (v : Space) (c : ℝ) => conjugatingWeight a R x*(‖v‖+‖c‖))
      (congrFun (vel t) x) (congrFun (sound t) x)).le.trans (bound t x)
  · intro t l
    rw [vel,sound]
    exact jets t l

end ChaplyginBlowup.Acoustic
