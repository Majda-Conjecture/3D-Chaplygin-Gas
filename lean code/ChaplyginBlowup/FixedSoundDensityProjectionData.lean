import ChaplyginBlowup.MassProjectionSoundSource
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra

/-! The fixed-order projection data come from the actual reciprocal
sound speed on the closed slab. Continuity of the derivative multipliers
is supplied by the finite spatial Sobolev trace. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 10000000 in
theorem exists_fixedSoundDensity_projectionData :
    ∃ C : ℝ, 0 < C ∧ ∀ {T P N : ℝ} (hP : 2 ≤ P) (hN : 0 < N)
    {m b : ℕ}, m ≤ b →
    ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    let ρ (y : SpaceTime) := (c y)⁻¹
    let A (t : I) (l : List Space) := orderedDerivative l (densityOperator (fun x => ρ (t,x)))
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    ∀ (U : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => U l t)) →
    (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ (t : I) j, j ≤ b+2 →
      MemLp (iteratedFDeriv ℝ j (fun x => c (t,x)-1)) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ j (fun x => c (t,x)-1)) 2 volume ≤ N) →
    let B := C*(P^(4*(b+3))*Real.exp (8*((b:ℝ)+3)^3)*N)
    (∀ t : I, ContDiff ℝ ∞ (fun x => ρ (t,x))) ∧
    (∀ (t : I) x, P⁻¹ ≤ ρ (t,x) ∧ ρ (t,x) ≤ P) ∧
    (∀ (t : I) (l : List Space), l.length ≤ m → MemLp (A t l) ∞ (volume : Measure Space)) ∧
    (∀ (t : I) (l : List Space), l.length < m →
      ContDiff ℝ 1 (A t l) ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ (A t l) x‖ ≤ D) ∧
    (∀ l : List Space, l.length ≤ m → ∀ (s : I) (ε : ℝ), 0 < ε →
      ∀ᶠ t in 𝓝 s, ∀ x, ‖A t l x-A s l x‖ ≤ ε) ∧
    (∀ (t : I) (l : List (Fin 3)), l ≠ [] → l.length ≤ m → ∀ x, ‖A t (l.map axis) x‖ ≤ B) := by
  obtain ⟨C,hC,hCap⟩ := exists_densityOperator_fixedDerivativeCap
  refine ⟨C,hC,?_⟩
  intro T P N hP hN m b hmb c v I ρ A hRange hc hv U hU hU₀ hLow B
  have hP₀ := zero_lt_two.trans_le hP
  have hPos (t : I) (x : Space) : 0 < c (t,x) := (inv_pos.mpr hP₀).trans_le (hRange t x).1
  have hρ (t : I) : ContDiff ℝ ∞ (fun x => ρ (t,x)) := (hc t).inv fun x => (hPos t x).ne'
  have hρRange (t : I) (x : Space) : P⁻¹ ≤ ρ (t,x) ∧ ρ (t,x) ≤ P := by
    refine ⟨(inv_le_inv₀ hP₀ (hPos t x)).mpr (hRange t x).2,?_⟩
    simpa only [ρ,inv_inv] using (inv_le_inv₀ (hPos t x) (inv_pos.mpr hP₀)).mpr (hRange t x).1
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)
  have hBounded : HasContinuousBoundedSpatialDerivativesTo m
      (fun (t : I) => densityOperator (fun x => ρ (t,x))) := by
    let f (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
    have hf (t : I) : ContDiff ℝ ∞ (f t) :=
      energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
    have hj := hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (n := m)
      le_rfl U f hf hU hU₀
    have h₀ := hj.map (WithLp.fstL 2 ℝ ℝ Space) hf
    change HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => c (t,x)-1) at h₀
    have h₁ : HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => c (t,x)) := by
      simpa only [sub_add_cancel] using h₀.add (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
        (fun t => (hc t).sub contDiff_const) (fun _ => contDiff_const)
    exact (h₁.inv (inv_pos.mpr hP₀) hc (fun t x => (hRange t x).1)).map L hρ
  have hSmooth (t : I) (l : List Space) : ContDiff ℝ ∞ (A t l) := contDiffOn_univ.mp
    (orderedDerivative_contDiffOn isOpen_univ l (L.contDiff.comp (hρ t)).contDiffOn)
  refine ⟨hρ,hρRange,?_,?_,?_,?_⟩
  · intro t l hl
    obtain ⟨F,_,hF⟩ := hBounded l hl
    apply memLp_top_of_bound (hSmooth t l).continuous.aestronglyMeasurable ‖F t‖
    exact Eventually.of_forall fun x => (congrArg norm (hF t x)).symm.trans_le ((F t).norm_coe_le_norm x)
  · intro t l hl
    choose F _ hF using fun i : Fin 3 => hBounded (axis i::l) (by simp only [List.length_cons]; omega)
    refine ⟨(hSmooth t l).of_le (by simp),∑ i, ‖F i t‖,Finset.sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
    intro x
    apply (opNorm_le_sum_axis _).trans
    apply Finset.sum_le_sum
    intro i _
    change ‖A t (axis i::l) x‖ ≤ ‖F i t‖
    exact (congrArg norm (hF i t x)).symm.trans_le ((F i t).norm_coe_le_norm x)
  · intro l hl s ε hε
    obtain ⟨F,hF,hRep⟩ := hBounded l hl
    filter_upwards [Metric.tendsto_nhds.mp (hF.tendsto s) ε hε] with t ht
    intro x
    change ‖orderedDerivative l _ x-orderedDerivative l _ x‖ ≤ ε
    rw [← hRep t x,← hRep s x,← dist_eq_norm]
    exact (BoundedContinuousFunction.dist_coe_le_dist (f := F t) (g := F s) x).trans ht.le
  · intro t l hl₀ hl x
    obtain ⟨_,hMem,hNorm,_⟩ := inverseSoundDensity_coefficient_bounds
      (b := b+2) (m := b+2) hP (by omega) le_rfl (hRange t) (hc t) hN hN
      (fun j hj => (hLow t j hj).1) (fun j hj => (hLow t j hj).2) (fun j hj => (hLow t j hj).2)
    have hBound := hCap (b := b) (by positivity) (hρ t)
      (fun w hw => ⟨hMem _ (by simpa only [List.length_map] using hw),hNorm w hw⟩)
      l hl₀ (hl.trans hmb) x
    simpa only [A,B,Nat.cast_add,Nat.cast_ofNat,show (b:ℝ)+2+1 = (b:ℝ)+3 by ring] using hBound

end ChaplyginBlowup.Acoustic
