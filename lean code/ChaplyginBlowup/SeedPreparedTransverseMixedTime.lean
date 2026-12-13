import ChaplyginBlowup.SeedPreparedRayCoefficientTime
import ChaplyginBlowup.SeedTransportAllTimeGrades
import ChaplyginBlowup.SeedFixedHistoryTransversePropagation
import ChaplyginBlowup.SeedAngularMaterialJets
import ChaplyginBlowup.SeedClosedStepTransverseSpatial

/-! All prescribed Eulerian time orders of an angular derivative of the
selected transverse profile. Use the actual projection of its remainder,
the material equation, and the zero initial value on the physical flow. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 6500000 in
theorem PreparedFiniteSeedHistory.transverse_mixed_time (b : ℕ)
    {τ₀ speed A Q At Qt B R P r M Mt : ℝ} (hτ₀ : 0 < τ₀) (hB : 0 ≤ B)
    (hR : 0 < R) (hP : 1 ≤ P) (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C R₀ Qe Hc Rc : ℝ, 0 < C ∧ 0 < R₀ ∧ 0 < Qe ∧ 0 < Hc ∧ 0 < Rc ∧
    ∀ {X τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ 1 → ∀ {N : ℕ} {w : Flow}
      {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := w.v z.1 z.2
    let W (z : SpaceTime) : SoundState := (v z,(w.ρ z.1 z.2)⁻¹)
    ∀ {k : ℕ} {L : SpaceTime → SoundState} {before : ℕ → SoundProfile} {U : SoundProfile}
      {κ : SpaceTime × ℝ → Space} {J J' : Set Space},
    ClosedProfileStepEquations T period k W L m before κ U J J' →
    IsCompact J → IsCompact J' → (∀ x θ, κ ((0,x),θ) = 0) →
    ∃ Rt : SoundProfile, ContDiffOn ℝ ∞ Rt Ω ∧
      EqOn Rt (fun e => let A (y : SpaceTime × ℝ) := L y.1 + before k y
        profileLinearized W A e + profileKnownForce k (m e.1) before e +
          (⟪m e.1,(A e).fst⟫ • (profileAngleDerivative (before 1) e).fst,0))
        ((Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) ∧
      let G (e : SpaceTime × ℝ) := -(phaseTransverse (m e.1) (Rt e).fst)
      ∀ j θ, ∀ D H : ℝ, R₀ ≤ D → 0 ≤ H →
      let ang := List.replicate j ((0,1):SpaceTime × ℝ)
      let u (z : SpaceTime) := orderedDerivativeWithin Ω ang κ (z,θ)
      let g (z : SpaceTime) := orderedDerivativeWithin Ω ang G (z,θ)
      let d (i : ℕ) := List.replicate i ((1,0):SpaceTime)
      let Rv := Qe*(1+12*D)
      let Rd := max Rc (max Rv D)
      let D₁ := ∑ i : Fin 3, ‖(lsmul ℝ ℝ (E := Space)).comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖
      let Kt := 1+(2:ℝ)^b*(‖ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)‖*Hc+D₁*Hc*(4*((8:ℝ)^b*Rd)))
      (∀ t : I, ∀ i ≤ b, SpatialGevreyL2
        (fun x => orderedDerivativeWithin S (d i) g (t,x)) (H*μ^2) D) →
      ∀ t : I, SpatialGevreyL2 (fun x => u (t,x)) (C*(H*μ^2*(t:ℝ))) Rv ∧
        ∀ i, 0 < i → i ≤ b → SpatialGevreyL2
          (fun x => orderedDerivativeWithin S (d i) u (t,x))
          (Kt^i*((1+C*τ₀)*H)*μ^2) ((8:ℝ)^i*Rd) := by
  obtain ⟨C,R₀,Qe,_,_,hC,h₀,hQe,_,_,propagate⟩ := PreparedFiniteSeedHistory.transverse_propagation
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) hτ₀ hB hR hP hr hM hMt
  obtain ⟨Hc,Rc,hHc,hRc,coeff⟩ := PreparedFiniteSeedHistory.ray_coefficient_time_grades b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) hB hR hP hr hM hMt
  refine ⟨C,R₀,Qe,Hc,Rc,hC,h₀,hQe,hHc,hRc,?_⟩
  intro X τ μ hτ leτ hμ hu N w φ m a P₂ V K data T I S Ω v W k L before U κ J J' step cJ cJ' init
  have hT : 0 < T := div_pos hτ hμ
  have sUnique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have oUnique : UniqueDiffOn ℝ Ω := sUnique.prod uniqueDiffOn_univ
  obtain ⟨smCoeff,gCoeff⟩ := coeff hτ hμ hu data
  have regular := data
  obtain ⟨_,_,_,_,_,_,sw,_,sm,_,_,_,geo,_⟩ := regular
  obtain ⟨sk,offK,Rt,Rl,sRt,_,raw,_,_,_,offR,_,law,_⟩ := step
  refine ⟨Rt,sRt,raw,?_⟩
  intro G j θ D H hD hH ang u g d Rv Rd D₁ Kt gF t
  have hn z (hz : z ∈ S) := (geo z hz).2.1
  have sg : ContDiffOn ℝ ∞ G Ω :=
    (((phaseTransverse_contDiffOn sm hn).comp contDiff_fst.contDiffOn (fun _ he => he.1)).clm_apply sRt.fst).neg
  let Btr (z : SpaceTime) := rayAmplitudeCoefficient (velocityJacobian v z) (m z)
  have material (z : SpaceTime) (hz : z ∈ S) (θ : ℝ) :
      fderivWithin ℝ (fun q => κ (q,θ)) S z (1,v z) = amplitudeRhs (velocityJacobian v z) (m z) (κ (z,θ))+G (z,θ) := by
    simpa only [G,sub_eq_add_neg] using law (z,θ) ⟨hz,mem_univ _⟩
  have linear (z : SpaceTime) (hz : z ∈ S) (θ : ℝ) :
      fderivWithin ℝ (fun q => κ (q,θ)) S z (1,v z) = Btr z (κ (z,θ))+G (z,θ) := by
    simpa only [Btr,rayAmplitudeCoefficient_apply] using material z hz θ
  have raw0 (t : I) : SpatialGevreyL2 (fun x => orderedDerivativeWithin Ω ang G ((t,x),θ)) (H*μ^2) D :=
    gF t 0 (Nat.zero_le _)
  have value := (propagate hτ leτ hμ data (cJ.union cJ') sk sg
    (fun s hs x hx angle => by
      have hxJ : x ∉ J := fun z => hx (Or.inl z)
      have hxJ' : x ∉ J' := fun z => hx (Or.inr z)
      exact ⟨offK s hs x hxJ' angle,by simp only [G,offR s hs x hxJ angle,Prod.fst_zero,map_zero,neg_zero]⟩)
    init material j θ hH hD raw0 t).1
  refine ⟨value,?_⟩
  have fixed := angularJets_material_equation_closed hT v Btr j sk sg linear
  have slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : SpaceTime × ℝ → E}
      (sz : ContDiffOn ℝ ∞ z Ω) : ContDiffOn ℝ ∞ (fun p => orderedDerivativeWithin Ω ang z (p,θ)) S :=
    (orderedDerivativeWithin_contDiffOn oUnique sz ang).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hp => ⟨hp,mem_univ _⟩)
  have d₀ := h₀.le.trans hD
  have rv₀ : 0 ≤ Rv := by dsimp only [Rv]; positivity
  have rc : Rc ≤ Rd := le_max_left _ _
  have rv : Rv ≤ Rd := (le_max_left _ _).trans (le_max_right _ _)
  have rd : D ≤ Rd := (le_max_right _ _).trans (le_max_right _ _)
  have H₀ : 0 ≤ (1+C*τ₀)*H := by positivity
  have Hl : H ≤ (1+C*τ₀)*H := (one_mul H).symm.le.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hC.le hτ₀.le)) hH)
  have time_eq : μ*T = τ := by dsimp only [T]; field_simp
  have muT : μ*(t:ℝ) ≤ τ₀ := (mul_le_mul_of_nonneg_left t.property.2 hμ.le).trans (time_eq.le.trans leτ)
  have time_nonneg : 0 ≤ (t:ℝ) := t.property.1
  have ini : SpatialGevreyL2 (fun x => u (t,x)) (((1+C*τ₀)*H)*μ) Rd := by
    apply spatialGevreyL2_mono (by positivity) rv₀ _ rv value
    calc
      C*(H*μ^2*(t:ℝ)) = (C*H*μ)*(μ*(t:ℝ)) := by ring
      _ ≤ (C*H*μ)*τ₀ := mul_le_mul_of_nonneg_left muT (by positivity)
      _ ≤ ((1+C*τ₀)*H)*μ := by nlinarith only [mul_nonneg hH hμ.le]
  intro i hi hib
  have grades := forced_transport_finite_time_grades hT hHc.le H₀ (hRc.le.trans rc) hμ.le hu b t
    v Btr u g sw.fst smCoeff (slice sk) (slice sg) (fun z hz => fixed z hz θ)
    (fun j hj => ⟨spatialGevreySup_mono (mul_nonneg hHc.le hμ.le) hRc.le le_rfl rc (gCoeff t j hj.le).1,
      spatialGevreySup_mono (mul_nonneg hHc.le hμ.le) hRc.le le_rfl rc (gCoeff t j hj.le).2,
      spatialGevreyL2_mono (mul_nonneg hH (sq_nonneg μ)) d₀ (mul_le_mul_of_nonneg_right Hl (sq_nonneg _))
        rd (gF t j hj.le)⟩) ini i hib
  simpa only [if_neg hi.ne'] using grades

end ChaplyginBlowup.Seed
