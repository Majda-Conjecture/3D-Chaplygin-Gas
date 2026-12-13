import ChaplyginBlowup.GeneralProfilePhaseGraphsFromCylinderWords
import ChaplyginBlowup.GeneralProfilePhaseGraphBudget
import ChaplyginBlowup.SoundProfileClosedResidual
import ChaplyginBlowup.SoundWeightedQuadratic
import ChaplyginBlowup.ScaledSlabSobolevBaseTrace

/-! The two weighted graphs for a single actual finite family. Both
share the closed physical slab, original phase and radial weight. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight
open Sobolev (angularFourierFactor angularFourierFactor_pos)

set_option maxHeartbeats 21500000 in
set_option synthInstance.maxHeartbeats 600000 in
/-- Use the actual finite state and normalized residual profiles in
the two graphs expected by the prepared-packet Newton assembly. -/
theorem exists_preparedPacket_scaledGraphs_of_completedProfileWords
    {T freq a R A r C H Hplus G D : ℝ} (hT : 0 < T) (hf : 1 ≤ freq)
    (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hA : 0 ≤ A) (hr : 1 ≤ r)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hHplus : 0 ≤ Hplus) (hG : 0 ≤ G) (hD : 0 ≤ D)
    (Z : SpaceTime → SoundState) (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile) (N b : ℕ) :
    let hfpos := zero_lt_one.trans_le hf
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let d := transverseLabelAngleAxis
    let K := Finset.Icc 1 N
    let ψ (z : ℝ × (Space × ℝ)) := fderivWithin ℝ φ S (z.1,z.2.1) (1,0)
    let P (z : SpaceTime × ℝ) := (Z z.1-((0,1):SoundState)) + ∑ i ∈ K, (freq⁻¹)^i • V i z
    let Q := normalizedProfileRemainderWithin S N freq⁻¹ Z φ V
    let U (z : SpaceTime) := Z z+∑ i ∈ K, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let J (F : SoundProfile) (j : ℕ) (t : I) (l : ℕ) := profileSlabTimeWordJet d 1 (profileSoundFibre F) j t l
    let μ := profileCylinderMeasure a R
    let A₀ := max A 33
    let r₀ := 6*r
    let A₂ := (2:ℝ)^15*(A₀+(1+A₀))
    let p : ℝ := 2*Real.pi
    let R₁ := 4*r₀
    let L := max 1 (G*(D*(4*R₁)+2)*Real.exp A₂)
    let H₁ (q o : ℕ) := (1+3*((q:ℝ)+1)*‖(lsmul ℝ ℝ : ℝ →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)‖*C)^q*
      (3*H)*r₀^(q+o)*Real.exp (Angle.phaseTraceShiftConstant*(1+A₀)*(1+((q+o:ℕ):ℝ))^16)
    let C₂ (q o : ℕ) := angularFourierFactor*(Real.sqrt (2/p+2*p)*(H₁ q o*R₁*Real.exp A₂))
    let Ader := (2:ℝ)^15*A₂
    let X := max (8*L) ((C₂ 2 0+C₂ 1 1)*(8*L)^b*(b.factorial:ℝ)^2*Real.exp (Ader*(b:ℝ)^16))
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ φ S →
    (∀ i ∈ K, ContDiffOn ℝ ∞ (V i) Ω ∧ ∀ z ∈ S, Function.Periodic (fun θ => V i (z,θ)) p) →
    (∀ n < N, EqOn (soundProfileCoefficient N n Z φ V) 0 (O ×ˢ (univ : Set ℝ))) →
    (∀ (t : I) n, 0 < n → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y => (y,φ (t,y))) x‖ ≤ D*weight n A G) →
    (∀ (t : I) j, j ≤ 2 → ∀ l x,
      ‖orderedWordJet d (profileSlabTimeSlice T ψ j t) x l‖ ≤ C*weight (l+j) A r) →
    (∀ (t : I) j, j ≤ 2 → ∀ l, MemLp (J P j t l) 2 μ ∧ lpNorm (J P j t l) 2 μ ≤ H*weight (l+j) A r) →
    (∀ (t : I) l, MemLp (J P 3 t l) 2 μ ∧ lpNorm (J P 3 t l) 2 μ ≤ Hplus*weight (l+3) A r) →
    (∀ (t : I) j, j ≤ 1 → ∀ l, MemLp (J Q j t l) 2 μ ∧ lpNorm (J Q j t l) 2 μ ≤ H*weight (l+j+1) A r) →
    (∀ (t : I) l, MemLp (J Q 2 t l) 2 μ ∧ lpNorm (J Q 2 t l) 2 μ ≤ Hplus*weight (l+2+1) A r) →
    1 ≤ X ∧ ∃ (states : ∀ n, ScaledSoundCorrectionSpace hT.le hfpos (b+n))
      (sources : ∀ n, ScaledSoundSourceSpace hT.le hfpos (b+n)),
      (∀ n (t : I), (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hfpos 2 (b+n) (states n) t :
        Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • (soundFibreEquiv (U (t,x))-soundRest)) ∧
      (∀ n (t : I), (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hfpos 1 (b+n) (sources n) t :
        Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x •
          soundFibreEquiv (Q (phaseGraph freq φ (t,x)))) ∧
      ∀ n, ‖states n‖+‖sources n‖ ≤ X^(n+1)*(n.factorial:ℝ)^2*Real.exp (Ader*(n:ℝ)^16) := by
  intro hfpos I S Ω O d K ψ P Q U J μ A₀ r₀ A₂ p R₁ L H₁ C₂ Ader X hZ hφ hV hCancel hSpace
    hψ hSt hStPlus hSrc hSrcPlus
  let : FiniteDimensional ℝ AcousticFibre :=
    FiniteDimensional.of_injective soundFibreEquiv.symm.toLinearEquiv.toLinearMap soundFibreEquiv.symm.injective
  have hP : ContDiffOn ℝ ∞ P Ω :=
    ((hZ.sub contDiffOn_const).comp contDiff_fst.contDiffOn (fun _ h => h.1)).add
      (ContDiffOn.sum fun j hj => ((hV j hj).1).const_smul _)
  have hPper (z : SpaceTime) (hz : z ∈ S) : Function.Periodic (fun θ => P (z,θ)) p := by
    intro θ
    change (Z z-((0,1):SoundState)) + (∑ j ∈ K, (freq⁻¹)^j • V j (z,θ+p)) =
      (Z z-((0,1):SoundState)) + ∑ j ∈ K, (freq⁻¹)^j • V j (z,θ)
    exact congrArg ((Z z-((0,1):SoundState)) + ·) (sum_congr rfl fun j hj =>
      congrArg ((freq⁻¹)^j • ·) ((hV j hj).2 z hz θ))
  obtain ⟨_,hQ,hQper,_⟩ := closedSoundProfileResidual_eq_normalized_of_profiles hT N hZ hφ hV hCancel hfpos.ne'
  have hΦ₂ := fun t j (hj : j < 2) l x => hψ t j hj.le l x
  have hΦ₁ := fun t j (hj : j < 1) l x => hψ t j (by omega) l x
  obtain ⟨state,stRead,stSize⟩ := exists_scaledSlabSobolevGraphs_of_weightedCylinderWords hT hf
    ha hR hA hr hC hH hC hHplus hG hD φ (soundFibreEquiv ∘ P) 2 0 hφ
    (soundFibreEquiv.contDiff.comp_contDiffOn hP)
    (fun z hz θ => congrArg soundFibreEquiv (hPper z hz θ)) hSpace hΦ₂ (fun t l x => hψ t 2 le_rfl l x)
    (fun t j hj l => by
      change MemLp (J P j t l) 2 μ ∧ lpNorm (J P j t l) 2 μ ≤ H*weight (l+j+0) A r
      simpa only [Nat.add_zero] using hSt t j hj l)
    (fun t l => by
      change MemLp (J P 3 t l) 2 μ ∧ lpNorm (J P 3 t l) 2 μ ≤ Hplus*weight (l+3+0) A r
      simpa only [Nat.add_zero] using hStPlus t l)
  obtain ⟨source,srRead,srSize⟩ := exists_scaledSlabSobolevGraphs_of_weightedCylinderWords hT hf
    ha hR hA hr hC hH hC hHplus hG hD φ (soundFibreEquiv ∘ Q) 1 1 hφ
    (soundFibreEquiv.contDiff.comp_contDiffOn hQ)
    (fun z hz θ => congrArg soundFibreEquiv (hQper z hz θ)) hSpace hΦ₁ (fun t l x => hψ t 1 (by omega) l x)
    hSrc hSrcPlus
  have hSum (j : ℕ) : ‖state j‖+‖source j‖ ≤
      (C₂ 2 0+C₂ 1 1)*(2:ℝ)^j*weight j A₂ L :=
    (add_le_add (stSize j) (srSize j)).trans_eq (by rw [add_mul,add_mul])
  have hFourier := angularFourierFactor_pos.le
  have hC₂ (q o : ℕ) : 0 ≤ C₂ q o := by
    dsimp only [C₂,H₁,R₁,r₀]
    have := zero_le_one.trans hr
    positivity
  have hA₂ : 0 ≤ A₂ := by dsimp only [A₂,A₀]; positivity
  obtain ⟨hX,hBudget⟩ := joint_phaseGraphBudget_of_order_bounds state source b hA₂ (le_max_left _ _)
    (add_nonneg (hC₂ 2 0) (hC₂ 1 1)) hSum
  refine ⟨hX,fun n => state (b+n),fun n => source (b+n),?_,?_,hBudget⟩
  · intro n t
    rw [scaledSlabSobolevBaseTrace_apply]
    apply (stRead (b+n) t).trans
    refine Filter.Eventually.of_forall (fun x => congrArg (conjugatingWeight a R x • ·) ?_)
    change soundFibreEquiv (P (phaseGraph freq φ (t,x))) = soundFibreEquiv (U (t,x))-soundRest
    have he : P (phaseGraph freq φ (t,x)) = U (t,x)-((0,1):SoundState) := by
      change Z (t,x)-((0,1):SoundState)+_ = Z (t,x)+_-((0,1):SoundState)
      abel
    rw [he,map_sub]
    rfl
  · intro n t
    rw [scaledSlabSobolevBaseTrace_apply]
    exact srRead (b+n) t

end ChaplyginBlowup.Acoustic
