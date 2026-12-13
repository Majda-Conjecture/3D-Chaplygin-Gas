import ChaplyginBlowup.SeedPreparedTransverseProjectionMixed
import ChaplyginBlowup.SeedTransverseCancelledField
import ChaplyginBlowup.SeedPreparedTransverseMixedTime
import ChaplyginBlowup.SeedPreparedIncomingGeometry

/-! Mixed estimates of the transverse velocity at any actual finite step,
starting with the five physical terms left after longitudinal cancellation.
Only the angular amplitude occurs in the right hand side of the energy estimate. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem PreparedFiniteSeedHistory.transverse_from_cancelled_input (b : ℕ)
    {τ₀ speed A Q At Qt B R P r M Mt : ℝ} (hτ₀ : 0 < τ₀) (hB : 0 ≤ B)
    (hR : 0 < R) (hP : 1 ≤ P) (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ Cp Dp C R₀ Qe Hc Rc : ℝ, 0 < Cp ∧ 0 < Dp ∧ 0 < C ∧ 0 < R₀ ∧ 0 < Qe ∧ 0 < Hc ∧ 0 < Rc ∧
    ∀ {X τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ 1 →
    ∀ {N k : ℕ}, 2 ≤ k → k ≤ N → ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := w.v z.1 z.2
    let W (z : SpaceTime) : SoundState := (v z,(w.ρ z.1 z.2)⁻¹)
    ∀ {ini before : ℕ → SoundProfile} {F L : SpaceTime → SoundState} {κ : SpaceTime × ℝ → Space}
      {U : SoundProfile} {J J' : Set Space},
    ini 2 = P₂ → FiniteProfileConstruction T period W m ini k before →
    (∀ i < k, V i = before i) → V k = (fun e => before k e+L e.1+(κ e,0)) →
    IsCompact J → IsCompact J' → ClosedProfileStepEquations T period k W L m before κ U J J' →
    (∀ y θ, κ ((0,y),θ) = 0) → (∀ s ∈ I, ∀ x ∉ J, L (s,x) = 0) →
    ContDiffOn ℝ ∞ F S → ContDiffOn ℝ ∞ L S →
    (∀ i ∈ Finset.Icc 1 k, ContDiffOn ℝ ∞ (before i) Ω) →
    EqOn (soundJetLinearizationWithin S W L) F S →
    EqOn F (fun z => -averageOf period (fun θ => profileKnownForce k (m z) before (z,θ)+
      (inner ℝ (m z) (before k (z,θ)).fst • (profileAngleDerivative (before 1) (z,θ)).fst,0))) O →
    let f := cancelledTransverseInput S k W F L m before
    let G (e : SpaceTime × ℝ) := -(phaseTransverse (m e.1) (f e))
    (∀ e ∈ Ω, fderivWithin ℝ (fun z => κ (z,e.2)) S e.1 (1,v e.1) =
      Ray.amplitudeRhs (velocityJacobian v e.1) (m e.1) (κ e)+G e) ∧
    ∀ j θ {H Rf : ℝ}, 0 ≤ H → 0 ≤ Rf →
      let α := List.replicate j ((0,1):SpaceTime × ℝ)
      let d (i : ℕ) := List.replicate i ((1,0):SpaceTime)
      let g (z : SpaceTime) := orderedDerivativeWithin Ω α f (z,θ)
      let u (z : SpaceTime) := orderedDerivativeWithin Ω α κ (z,θ)
      let D := max R₀ (2*max Dp Rf)
      let Rv := Qe*(1+12*D)
      let Rd := max Rc (max Rv D)
      let D₁ := ∑ i : Fin 3, ‖(lsmul ℝ ℝ (E := Space)).comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖
      let Kt := 1+(2:ℝ)^b*(‖ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)‖*Hc+D₁*Hc*(4*((8:ℝ)^b*Rd)))
      (∀ (t : I) i, i ≤ b → SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) g (t,x)) (H*μ^2) Rf) →
      ∀ t : I, SpatialGevreyL2 (fun x => u (t,x)) (C*((Cp*H)*μ^2*(t:ℝ))) Rv ∧
        ∀ i, 0 < i → i ≤ b → SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) u (t,x))
          (Kt^i*((1+C*τ₀)*(Cp*H))*μ^2) ((8:ℝ)^i*Rd) := by
  obtain ⟨Cp,Dp,hCp,hDp,project⟩ := PreparedFiniteSeedHistory.signed_transverse_projection_mixed b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) hB hR hP hr hM hMt
  obtain ⟨C,R₀,Qe,Hc,Rc,hC,hR₀,hQe,hHc,hRc,energy⟩ := PreparedFiniteSeedHistory.transverse_mixed_time b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) hτ₀ hB hR hP hr hM hMt
  refine ⟨Cp,Dp,C,R₀,Qe,Hc,Rc,hCp,hDp,hC,hR₀,hQe,hHc,hRc,?_⟩
  intro X τ μ hτ leτ hμ hu N k hk kN w φ m a P₂ V K hist T I S O Ω v W
    ini before F L κ U J J' h₂ prior early cur cJ cJ' step init off sF sL reg eq form f G
  have hT : 0 < T := div_pos hτ hμ
  obtain ⟨sW,sm,hn,_,move,par,_⟩ := PreparedFiniteSeedHistory.incoming_transverse_geometry hist hT kN ini before L κ U J J'
    h₂ prior early cur step cJ cJ' off
  obtain ⟨sf,_,law,Rt,sRt,_,rep,seen⟩ := ClosedProfileStepEquations.cancelled_transverse_source hT
    (one_le_two.trans hk) step sW sm hn move sF sL reg par eq form
  obtain ⟨R',sR',rep',use⟩ := energy hτ leτ hμ hu hist step cJ cJ' init
  have sub : O ×ˢ (univ : Set ℝ) ⊆ Ω := prod_mono (prod_mono Ioo_subset_Icc_self Subset.rfl) Subset.rfl
  have dense : Ω ⊆ closure (O ×ˢ (univ : Set ℝ)) := by
    simp only [Ω,S,O,I,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Subset.rfl]
  have same : EqOn R' Rt Ω := Set.EqOn.of_subset_closure (fun _ he => (rep' he).trans (rep he).symm)
    sR'.continuousOn sRt.continuousOn sub dense
  have rhs : EqOn (fun e => -(phaseTransverse (m e.1) (R' e).fst)) G Ω :=
    fun e he => (congrArg (fun q : SoundState => -(phaseTransverse (m e.1) q.fst)) (same he)).trans (seen he)
  refine ⟨law,?_⟩
  intro j θ H Rf hH hRf α d g u D Rv Rd D₁ Kt raw
  apply use j θ D (Cp*H) (le_max_left _ _) (mul_nonneg hCp.le hH)
  intro t i hi
  have proj := (project hτ hμ hu hist f sf).2 t j θ (mul_nonneg hH (sq_nonneg μ)) hRf (raw t) i hi
  have angle_eq : EqOn
      (fun z => orderedDerivativeWithin Ω α (fun e => -(phaseTransverse (m e.1) (R' e).fst)) (z,θ))
      (fun z => orderedDerivativeWithin Ω α G (z,θ)) S :=
    fun z hz => orderedDerivativeWithin_congr_eqOn rhs α (show (z,θ) ∈ Ω from ⟨hz,mem_univ θ⟩)
  have time_eq (x : Space) := orderedDerivativeWithin_congr_eqOn angle_eq (d i)
    (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  change SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i)
    (fun z => orderedDerivativeWithin Ω α (fun e => -(phaseTransverse (m e.1) (R' e).fst)) (z,θ)) (t,x))
    (Cp*H*μ^2) D
  simp_rw [time_eq]
  apply spatialGevreyL2_mono (by positivity : 0 ≤ Cp*(H*μ^2)) (by positivity : 0 ≤ 2*max Dp Rf)
    (mul_assoc Cp H (μ^2)).symm.le (le_max_right _ _) proj

end ChaplyginBlowup.Seed
