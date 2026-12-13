import ChaplyginBlowup.SeedPhaseGraphGevreyTwo
import ChaplyginBlowup.PhaseGraphClosedTimeProperties
import ChaplyginBlowup.ClosedSlabOrderedCalculus
import ChaplyginBlowup.CoordinateJetNorm
import ChaplyginBlowup.SoundWeightedQuadratic

/-! Transfer a normalized cylindrical time derivative to one physical spatial
word. The time derivative is taken within the original closed interval.
Both powers of the physical frequency and the linear fibre map are explicit. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev DerivativeWeight

set_option maxHeartbeats 8000000 in
theorem physical_phase_word_of_cylinder {T p freq A R G D : ℝ}
    (ht : 0 < T) (hp : 0 < p) (hf : 1 ≤ freq) (ha : 0 ≤ A) (hr : 1 ≤ R)
    (hg : 0 ≤ G) (hd : 0 ≤ D) {K : Set Space} (hk : IsClosed K) (i : ℕ) (l : List (Fin 3))
    (φ : SpaceTime → ℝ) (F : SoundProfile) (L : SoundState →L[ℝ] AcousticFibre) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let P := ((phaseScaledTimeOperatorWithin S freq⁻¹ φ)^[i]) F
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) p))
    let B := L ∘ F ∘ phaseGraph freq φ
    let jet := orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) B
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ F Ω →
    (∀ z ∈ S, Function.Periodic (fun θ => F (z,θ)) p) → (∀ t ∈ I, ∀ x ∉ K, ∀ θ, F ((t,x),θ) = 0) →
    ∀ (t : I), (∀ n, 0 < n → ∀ x, ‖iteratedFDeriv ℝ n (fun y => (y,φ (t,y))) x‖ ≤ D*weight n 0 G) →
    (∀ n, eLpNorm (iteratedFDeriv ℝ n (fun y : Space × ℝ => P ((t,y.1),y.2))) 2 ν ≤ ENNReal.ofReal (A*weight n 0 R)) →
    eLpNorm (orderedDerivative (l.map axis) (fun x => jet (t,x))) 2 volume ≤
      ENNReal.ofReal (freq^(i+l.length)*
        ((‖L‖*(Real.sqrt (2/p+2*p)*(A*R)))*weight l.length 0 (G*(D*(4*R)+2)))) := by
  intro I S Ω P ν B jet sφ sF per off t phase words
  have pos := zero_lt_one.trans_le hf
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  have sg : ContDiffOn ℝ ∞ (phaseGraph freq φ) S := contDiffOn_id.prodMk (sφ.const_smul freq)
  have scomp := sF.comp sg (fun _ h => ⟨h,mem_univ _⟩)
  obtain ⟨sP,pP,_⟩ := phaseScaledTimeOperatorWithin_iterate_properties (I := I) hk (r := freq⁻¹) (p := p) i hs sφ sF per off
  let A₀ (y : Space × ℝ) := P ((t,y.1),y.2)
  have emb : ContDiff ℝ ∞ (fun y : Space × ℝ => (((t:ℝ),y.1),y.2)) :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  have sa : ContDiff ℝ ∞ A₀ := contDiffOn_univ.mp
    (sP.comp emb.contDiffOn (fun y _ => ⟨⟨t.property,mem_univ y.1⟩,mem_univ y.2⟩))
  have st : ContDiff ℝ ∞ (fun x => φ (t,x)) := contDiffOn_univ.mp
    (sφ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
  let U (x : Space) := A₀ (x,freq*φ (t,x))
  have su : ContDiff ℝ ∞ U := sa.comp (contDiff_id.prodMk (st.const_smul freq))
  have cylinder := seedPhaseGraph_weighted_spatialJets_gevreyTwo volume hp ha hr hg hd hf
    (fun _ => 1) measurable_const st sa (fun x => pP (t,x) ⟨t.property,mem_univ x⟩) phase
    (fun n => by simpa only [one_smul] using words n) l.length
  have height : eLpNorm (iteratedFDeriv ℝ l.length U) 2 volume ≤ ENNReal.ofReal
      (freq^l.length*((Real.sqrt (2/p+2*p)*(A*R))*weight l.length 0 (G*(D*(4*R)+2)))) := by
    simpa only [one_smul,U] using cylinder
  let M : SoundState →L[ℝ] AcousticFibre := freq^i • L
  have eq : (fun x => jet (t,x)) = M ∘ U := by
    funext x
    have h : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ x⟩
    let d := List.replicate i ((1,0):SpaceTime)
    have rate := phaseScaledTimeOperatorWithin_iterate_eval hs pos.ne' sφ sF i h
    change (freq⁻¹)^i • orderedDerivativeWithin S d (F ∘ phaseGraph freq φ) (t,x) = U x at rate
    have uns := congrArg (fun y : SoundState => freq^i • y) rate
    have cancel : freq^i*(freq⁻¹)^i = 1 := by rw [inv_pow,mul_inv_cancel₀ (pow_ne_zero _ pos.ne')]
    have read : orderedDerivativeWithin S d (F ∘ phaseGraph freq φ) (t,x) = freq^i • U x := by
      simpa only [smul_smul,cancel,one_smul] using uns
    have post := orderedDerivativeWithin_map hs scomp L d h
    change jet (t,x) = L (orderedDerivativeWithin S d (F ∘ phaseGraph freq φ) (t,x)) at post
    exact post.trans ((congrArg L read).trans (L.map_smul _ _))
  rw [eq]
  have val (x : Space) : ‖orderedDerivative (l.map axis) (M ∘ U) x‖ ≤
      (freq^i*‖L‖)*‖iteratedFDeriv ℝ l.length U x‖ := by
    have id := orderedDerivative_map isOpen_univ (l.map axis) M su.contDiffOn (mem_univ x)
    have word : ‖orderedDerivative (l.map axis) U x‖ ≤ ‖iteratedFDeriv ℝ l.length U x‖ := by
      simpa only [List.ofFn_get,coordinateJet] using norm_coordinateJet_le_iteratedFDeriv su l.length l.get x
    rw [id]
    change ‖M (orderedDerivative (l.map axis) U x)‖ ≤ _
    have mul : ‖M‖ = freq^i*‖L‖ := by simp only [M,norm_smul,Real.norm_of_nonneg (pow_nonneg pos.le i)]
    have bound := (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left word (norm_nonneg M))
    simpa only [mul] using bound
  have hnorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := (volume : Measure Space)) (Filter.Eventually.of_forall val) (2:ℝ≥0∞)
  apply hnorm.trans
  apply (mul_le_mul' le_rfl height).trans_eq
  rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg pos.le i) (norm_nonneg L)),pow_add]
  congr 1
  ring

end ChaplyginBlowup.Seed
