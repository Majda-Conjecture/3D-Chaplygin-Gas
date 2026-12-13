import ChaplyginBlowup.FirstPacketReflectedNewtonInputs
import ChaplyginBlowup.ManuscriptExactPacketStateFlow
import ChaplyginBlowup.OuterFiniteGraphPhysicalState
import ChaplyginBlowup.ManuscriptNewtonTrialNeighborhoodMonotone

/-! Exact closed-slab correction and forward and inverse particle maps for
the reflected finite sound sum at its physical packet frequency. -/

noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Ray Sobolev TimeSobolev Newton

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 31000000 in
/-- The same conjugated base, its exact correction, and the closed forward
and inverse particle maps of the resulting physical solution. -/
def FirstPacketExactStateFlowAtRadius {T freq R : ℝ} (hT : 0 < T) (hf : 1 ≤ freq) (hR : 1 ≤ R)
    (q bLin b : ℕ) (hb : 6 ≤ b) (N : ℕ) (Z₀ : SpaceTime → SoundState) (corrected : Flow)
    (Cinv κ₀ Qmax ε C Bphys γ Cq Dq : ℝ) : Prop :=
  let G := 1+Real.log freq
  let d₀ := 1+bLin+9
  let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
  let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
  let p := zero_lt_one.trans_le hf
  let lower (n : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b n)
  let readout (n : ℕ) := scaledSoundSourceNewtonReadout hT.le p (b+n)
  let trace := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
  let Aop := weightedSoundRestLinear hT.le p b (5/4) (zero_lt_one.trans_le hR)
  let Bop := weightedSoundBilinear hT.le p (by norm_num : 0 ≤ (5:ℝ)/4)
    (zero_lt_one.trans_le hR) b ((by decide : 2 ≤ 6).trans hb)
  let AL := angularFourierFactor • Aop
  let BB := angularFourierFactor • Bop
  let u₀ (t : Icc (0:ℝ) T) (x : Space) := soundFibreEquiv (Z₀ (t,x))-soundRest
  (∀ t, Continuous (u₀ t)) ∧
  ∃ base : ScaledSoundCorrectionSpace hT.le p b,
    (∀ t : Icc (0:ℝ) T, (trace base t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight (5/4) R x • u₀ t x) ∧
    trace base = soundTraceReflection T (trace base) ∧
    carlemanOrderNorm G freq lower base ≠ ⊤ ∧
    carlemanOrderNorm G freq lower base+ENNReal.ofReal (freq^N)*
      carlemanOrderNorm G freq readout (AL base+BB base base) ≤
        ENNReal.ofReal (Real.exp (2*G)) ∧
    ManuscriptNewtonTrialNeighborhood hT.le p (1/2) 2 (1/2) Cinv κ₀ Qmax ε C dLow Bphys G
      (5/4) R γ bLin b base ∧
    ∃ (z : ScaledSoundCorrectionSpace hT.le p b) (u : Icc (0:ℝ) T → Space → AcousticFibre)
      (U : Fin 3 → List Space → Trace T EnergySpace) (ζ : Fin 3 → ℝ → Space → AcousticFibre),
      let flow : Flow := ⟨fun t x => (u (projIcc 0 T hT.le t) x).snd,
        fun t x => ((u (projIcc 0 T hT.le t) x).fst+1)⁻¹⟩
      let bound := freq^(-(N:ℝ)+Dq)
      corrected = flow ∧ SolvesOn corrected T ∧
      (∀ x, corrected.ρ 0 x = (Z₀ (0,x)).snd⁻¹) ∧
      (∃ M : ℝ, ∀ (t : Icc (0:ℝ) T) x,
        conjugatingWeight (5/4) R x*(‖corrected.v t x‖+‖(corrected.ρ t x)⁻¹-1‖) ≤ M) ∧
      (∀ (t : Icc (0:ℝ) T) (l : List (Fin 3)),
        MemLp (orderedDerivative (l.map axis) (corrected.v t)) 2 volume ∧
        MemLp (orderedDerivative (l.map axis) (fun x => (corrected.ρ t x)⁻¹-1)) 2 volume) ∧
      (∀ (t : Icc (0:ℝ) T) x, corrected.ρ t (-x) = corrected.ρ t x ∧ corrected.v t (-x) = -corrected.v t x) ∧
      (∀ (t : Icc (0:ℝ) T) x, (1/2:ℝ) ≤ (u t x).fst+1 ∧ (u t x).fst+1 ≤ 2 ∧
        ‖(u t x).snd‖ ≤ (1/2:ℝ)*((u t x).fst+1)) ∧
      6 ≤ N ∧ Dq+(q:ℝ)+20 ≤ N ∧ 2*Cq+4 ≤ (N:ℝ) ∧ (Cq+γ)*G ≤ (N:ℝ)*Real.log freq ∧
      carlemanOrderNorm ((3/2:ℝ)*G) freq lower z ≤
        ENNReal.ofReal (Real.exp (-((N:ℝ)*Real.log freq)+Cq*G)) ∧
      carlemanOrderNorm ((3/2:ℝ)*G) freq lower z ≤ ENNReal.ofReal bound ∧
      scaledSoundCorrectionConstraint hT.le p b z = 0 ∧
      (∀ t, (trace (base+z) t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight (5/4) R x • u t x) ∧
      ContDiffOn ℝ ∞ (fun y : SpaceTime => u (projIcc 0 T hT.le y.1) y.2)
        (Icc 0 T ×ˢ (univ : Set Space)) ∧
      (∀ (i : Fin 2) t x, HasDerivAt (fun s => ζ i.castSucc s x) (ζ i.succ t x) t) ∧
      (∀ (t : Icc (0:ℝ) T) x, ζ 0 t x = u t x-u₀ t x) ∧
      (∀ i (t : Icc (0:ℝ) T), (U i [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight (5/4) R x • ζ i t x) ∧
      (∀ i k t, HasSpatialWeakDerivativesTo k (fun w => U i w t)) ∧
      (∀ i, angularFourierFactor*‖spatialSobolevTraceSize (U i) q‖ ≤ bound) ∧
      (∀ i (l : List (Fin 3)), l.length ≤ q → ∀ (t : Icc (0:ℝ) T) x,
        conjugatingWeight (5/4) R x*‖orderedDerivative (l.map axis) (ζ i t) x‖ ≤ bound) ∧
      ∃ (c : SpaceTime → ℝ) (v : SpaceTime → Space) (Bg : List Space → Trace T EnergySpace)
        (g : ManuscriptNewtonTrialLowGeometry T (1/2) 2 (1/2) Cinv κ₀ Qmax ε C dLow Bphys G (5/4) R bLin c v Bg)
        (Φ : ℝ → Space ≃ₜ Space),
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        let X (y : SpaceTime) := Φ y.1 y.2
        let Y (y : SpaceTime) := (Φ y.1).symm y.2
        ContDiff ℝ 2 c ∧ ContDiff ℝ 2 v ∧ ContDiffOn ℝ ∞ v S ∧
        Nonempty (ClosedBackgroundSobolevPath hT c 1) ∧ Nonempty (ClosedBackgroundSobolevPath hT v 0) ∧
        (∀ (t : I) x, c (t,x) = (u t x).fst+1 ∧ v (t,x) = (u t x).snd) ∧
        EqOn X g.X S ∧ EqOn Y g.Y S ∧ (∀ x, X (0,x) = x) ∧ ClosedSlabFlowRegularity T X v ∧
        (∀ y ∈ S, ‖velocityJacobian X y‖ ≤ g.flow_bound ∧ ‖inverseFlowJacobian X y‖ ≤ g.flow_bound) ∧
        (∀ t : I, ContDiff ℝ ∞ (fun x => X (t,x)) ∧ ContDiff ℝ ∞ (fun x => Y (t,x))) ∧
        (∀ m, ContDiffOn ℝ 1 (fun y : SpaceTime => iteratedFDeriv ℝ m (fun x => X (y.1,x)) y.2) S) ∧
        (∀ m, ContDiffOn ℝ 1 (fun y : SpaceTime => iteratedFDeriv ℝ m (fun x => Y (y.1,x)) y.2) S)

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 31000000 in
theorem exists_packet_exact_state_flow_of_reflected_newton_inputs
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {Cinv κ₀ Qmax Bphys γ : ℝ} (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax) (hγ : 0 ≤ γ)
    (q bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
    ∃ (ε C Cq Dq : ℝ) (Nmin : ℕ), 0 < ε ∧ 0 < C ∧ 0 < Cq ∧
      Dq = (1+(Real.log 2)⁻¹)*(Cq+γ) ∧ max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q+20)) ≤ Nmin ∧
      ∀ {T freq R : ℝ} (hT : 0 < T) (hf₂ : 2 ≤ freq) (hR : 1 ≤ R), T ≤ R →
        ∀ (N : ℕ), Nmin ≤ N → ∀ (Z₀ : SpaceTime → SoundState) {ε₀ : ℝ}, ε₀ ≤ ε →
          FirstPacketReflectedNewtonInputsAtRadius hT (one_le_two.trans hf₂) hR bLin b
            ((by decide : 6 ≤ 5+10).trans ((Nat.add_le_add_right hLin 10).trans hb)) N Z₀
            Cinv κ₀ Qmax ε₀ C Bphys γ →
          ∃ corrected : Flow, FirstPacketExactStateFlowAtRadius hT (one_le_two.trans hf₂) hR q bLin b
            ((by decide : 6 ≤ 5+10).trans ((Nat.add_le_add_right hLin 10).trans hb)) N Z₀ corrected
            Cinv κ₀ Qmax ε C Bphys γ Cq Dq := by
  let d₀ := 1+bLin+9
  let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
  let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
  have hdLow : 1 ≤ dLow := by
    dsimp only [dLow]
    exact_mod_cast (show 1 ≤ max d₀ (max k₀ 1)+1 from Nat.le_add_left 1 _)
  obtain ⟨ε,C,Cq,Dq,Nmin,hε,hC,hCq,hLoss,hOrder,solve⟩ :=
    exists_manuscriptExactPacketStateFlow_at_frequency basis (d := 1/2) (D := 2) (ν := 1/2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hInv hκ₀ hQmax q bLin b hLin hb hq
      dLow hdLow (Bphys := Bphys) hγ
  refine ⟨ε,C,Cq,Dq,Nmin,hε,hC,hCq,hLoss,hOrder,?_⟩
  intro T freq R hT hf₂ hR hTime N hCut Z₀ ε₀ hSmall inputs
  obtain ⟨slices,base,rep,reflected,finite,joint,narrow⟩ := inputs
  have trial := ManuscriptNewtonTrialNeighborhood.mono_radial_budget hSmall narrow
  let u₀ (t : Icc (0:ℝ) T) (x : Space) := soundFibreEquiv (Z₀ (t,x))-soundRest
  obtain ⟨z,u,U,ζ,solves,initial,rest⟩ := @solve T (5/4) R freq hT hf₂ (by norm_num) (by norm_num)
    hR hTime N hCut base u₀ slices rep reflected joint trial
  let physical : Flow := ⟨fun t x => (u (projIcc 0 T hT.le t) x).snd,
    fun t x => ((u (projIcc 0 T hT.le t) x).fst+1)⁻¹⟩
  have complete := rest
  obtain ⟨_parity,_range,_six,_gap,_history,_order,_size,_accuracy,_zero,_trace,smooth,
    _time,difference,coef,allOrders,_⟩ := complete
  have continuousSlice (t : Icc (0:ℝ) T) : Continuous (u t) := by
    have h := smooth.continuousOn.comp_continuous (continuous_const.prodMk (continuous_id (X := Space)))
      (fun x => show ((t:ℝ),x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨t.property,mem_univ x⟩)
    change Continuous (u (projIcc 0 T hT.le (t:ℝ))) at h
    rwa [projIcc_of_mem hT.le t.property] at h
  have weightedDifference (t : Icc (0:ℝ) T) : (U 0 [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight (5/4) R x • (u t x-u₀ t x) := by
    filter_upwards [coef 0 t] with x hx
    rw [hx,difference t x]
  obtain ⟨decay,regularity⟩ := corrected_slab_fields_of_finite_carleman_base
    (G := 1+Real.log freq) hT (zero_lt_two.trans_le hf₂) (by norm_num : 0 ≤ (5:ℝ)/4)
    (by norm_num) hR b base finite u₀ u (U 0) continuousSlice rep weightedDifference (allOrders 0)
  refine ⟨physical,?_⟩
  unfold FirstPacketExactStateFlowAtRadius
  refine ⟨slices,base,rep,reflected,finite,joint,trial,z,u,U,ζ,rfl,solves,?_,decay,regularity,rest⟩
  intro x
  rw [initial x]
  change (((Z₀ (0,x)).snd-1)+1)⁻¹ = (Z₀ (0,x)).snd⁻¹
  rw [sub_add_cancel]

end ChaplyginBlowup.Seed
