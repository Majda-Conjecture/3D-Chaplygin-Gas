import ChaplyginBlowup.OuterSpatialJetLimit
import ChaplyginBlowup.OuterSoundEquationLimit

/-! Compose the ordinary velocity and sound-speed estimates with the exact
Euler equations of the same layer sequence in the reference-singularity proposition. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- Each nonnegative component is bounded by the norm of the sum on the same time interval. -/
theorem norm_le_norm_add_of_nonneg_traces {T : ℝ} (a b : Trace T ℝ)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) : ‖a‖ ≤ ‖a+b‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  rw [Real.norm_of_nonneg (ha t)]
  exact (le_add_of_nonneg_right (hb t)).trans
    ((Real.le_norm_self ((a+b) t)).trans ((a+b).norm_coe_le_norm t))

/-- Given the exact layers and their ordinary one-step Sobolev estimates,
construct smooth jets of one limiting sound field up to the first singular
time. The velocity error on each older interval retains the frequency tail. -/
theorem exists_outer_reference_sound_limit {z T : ℝ} (hz : 2 ≤ z)
    (u : ℕ → Flow) (S τ : ℕ → ℝ) (hτ : Monotone τ)
    (hu : ∀ n, SolvesOn (u n) (S n)) (hLive : ∀ j n, j ≤ n → τ j < S n)
    (hCover : ∀ t ∈ Ico 0 T, ∃ j, t < τ j)
    (q : ℕ → ℕ) (hq : Monotone q) (hqTop : Tendsto q atTop atTop)
    (V : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 Space))
    (C : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 ℝ))
    (hV : ∀ n t, HasSpatialWeakDerivativesTo (q n) (fun l => V n l t))
    (hC : ∀ n t, HasSpatialWeakDerivativesTo (q n) (fun l => C n l t))
    (hV₀ : ∀ n t, (V n [] t : Space → Space) =ᵐ[volume]
      fun x => (u (n+1)).v t x-(u n).v t x)
    (hC₀ : ∀ n t, (C n [] t : Space → ℝ) =ᵐ[volume]
      fun x => ((u (n+1)).ρ t x)⁻¹-((u n).ρ t x)⁻¹)
    (hStep : ∀ n, ‖spatialSobolevTraceSize (V n) (q n)+spatialSobolevTraceSize (C n) (q n)‖ ≤
      (outerLayerFrequency z n)⁻¹) :
    let A := Ico (0:ℝ) T ×ˢ (univ : Set Space)
    ∃ (Z : List (Fin 3) → SpaceTime → AcousticFibre) (M : ℝ), 0 < M ∧
      (∀ l, ContDiffOn ℝ ∞ (Z l) A) ∧
      (∀ l p, p ∈ A → HasFDerivWithinAt (Z l) (soundJetDifferential l (fun w => Z w p)) A p) ∧
      (∀ (l : List (Fin 3)) j, TendstoUniformlyOn (fun n (p : SpaceTime) =>
        orderedDerivative (l.map axis) (fun x => flowSoundField (u n) (p.1,x)) p.2)
        (Z l) atTop (Icc 0 (τ j) ×ˢ univ)) ∧
      ∀ (l : List (Fin 3)) n, l.length+2 ≤ q n → ∀ p ∈ Icc 0 (τ n) ×ˢ (univ : Set Space),
        ‖(Z l p).snd-orderedDerivative (l.map axis) ((u n).v p.1) p.2‖ ≤
          M*(2*(outerLayerFrequency z n)⁻¹) := by
  intro A
  let U := fun n => flowSoundField (u n)
  let P := WithLp.fstL 2 ℝ ℝ Space
  let Q := WithLp.sndL 2 ℝ ℝ Space
  have hSlice (n j : ℕ) (hjn : j ≤ n) (t : Icc (0:ℝ) (τ j)) :
      ContDiff ℝ ∞ (fun x => U n (t,x)) :=
    (flowSoundField_contDiffOn (hu n)).comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ⟨⟨t.property.1,t.property.2.trans_lt (hLive j n hjn)⟩,trivial⟩)
  let v := fun n p => Q (U n p)
  let c := fun n p => P (U n p)
  have hCRep (n : ℕ) (t : Icc (0:ℝ) (τ n)) :
      (C n [] t : Space → ℝ) =ᵐ[volume] fun x => c (n+1) (t,x)-c n (t,x) := by
    filter_upwards [hC₀ n t] with x hx
    change _ = (((u (n+1)).ρ t x)⁻¹-1)-(((u n).ρ t x)⁻¹-1)
    rw [hx]
    ring
  obtain ⟨Zv,M,hM,hZv,hTail⟩ := exists_outer_spatial_jet_limit hz τ hτ q hq hqTop v V
    (fun n t => Q.contDiff.comp (hSlice n n le_rfl t))
    (fun n t => Q.contDiff.comp (hSlice (n+1) n (Nat.le_succ n) t)) hV hV₀ (fun n =>
      (norm_le_norm_add_of_nonneg_traces _ _ (fun _ => Real.sqrt_nonneg _)
        (fun _ => Real.sqrt_nonneg _)).trans (hStep n))
  obtain ⟨Zc,_,_,hZc,_⟩ := exists_outer_spatial_jet_limit hz τ hτ q hq hqTop c C
    (fun n t => P.contDiff.comp (hSlice n n le_rfl t))
    (fun n t => P.contDiff.comp (hSlice (n+1) n (Nat.le_succ n) t)) hC hCRep (fun n => by
      have hb := hStep n
      rw [add_comm] at hb
      exact (norm_le_norm_add_of_nonneg_traces _ _ (fun _ => Real.sqrt_nonneg _)
        (fun _ => Real.sqrt_nonneg _)).trans hb)
  let Z (l : List (Fin 3)) (p : SpaceTime) := energyPairMap (Zc l p,Zv l p)
  have hLim (l : List (Fin 3)) (j : ℕ) :
      TendstoUniformlyOn (fun n (p : SpaceTime) => orderedDerivative (l.map axis)
        (fun x => U n (p.1,x)) p.2) (Z l) atTop (Icc 0 (τ j) ×ˢ univ) := by
    have hp := (hZc l j).prodMk (hZv l j)
    have h := energyPairMap.uniformContinuous.comp_tendstoUniformlyOn hp
    have hDiag := fun s hs => (tendsto_id.prodMk tendsto_id).eventually (h s hs)
    apply TendstoUniformlyOn.congr hDiag
    filter_upwards [eventually_ge_atTop j] with n hn p hp
    let t : Icc (0:ℝ) (τ j) := ⟨p.1,hp.1⟩
    have hU := hSlice n j hn t
    change energyPairMap (orderedDerivative (l.map axis) (P ∘ fun x => U n (t,x)) p.2,
      orderedDerivative (l.map axis) (Q ∘ fun x => U n (t,x)) p.2) = _
    rw [orderedDerivative_map isOpen_univ _ P hU.contDiffOn (mem_univ _),
      orderedDerivative_map isOpen_univ _ Q hU.contDiffOn (mem_univ _)]
    rfl
  obtain ⟨hs,hd⟩ := outer_sound_limit_smooth_of_spatial_jets u S τ hu hLive hCover Z hLim
  exact ⟨Z,M,hM,hs,hd,hLim,hTail⟩

end ChaplyginBlowup.Acoustic
