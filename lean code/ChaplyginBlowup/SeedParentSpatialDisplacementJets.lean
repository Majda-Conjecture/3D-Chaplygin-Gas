import ChaplyginBlowup.SeedTwoTimeFlowSpatialDerivativeClass
import ChaplyginBlowup.SeedWeightedSpatialTensorSup

/-! The parent particle maps already chosen for the first packet, on its
actual time window. The seed bounds are restricted from their original
horizon, retaining the same flow and the same logarithmic constants. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic

/-- On the smaller window retain the same state extension, particle
maps, weight and logarithmic constants from the parent. -/
theorem restrict_parent_state_and_flow {f : Flow} {T U a R B Bflow : ℝ}
    (state : WeightedSeedStateClass f U a R B) (flow : HasSeedFlowDistortion f U Bflow)
    (ht : T ≤ U) : WeightedSeedStateClass f T a R B ∧ HasSeedFlowDistortion f T Bflow := by
  have sub : Icc (0:ℝ) T ⊆ Icc 0 U := Icc_subset_Icc_right ht
  let inc (t : Icc (0:ℝ) T) : Icc (0:ℝ) U := ⟨t,sub t.property⟩
  constructor
  · obtain ⟨V,H,K,A,reg,read,dt,hH,hK,hA,price,jets⟩ := state
    exact ⟨V,H,K,A,reg,fun t => read (inc t),dt,hH,hK,hA,price,fun i j t => jets i j (inc t)⟩
  · obtain ⟨K,X,Y,one,price,initial,rate,right,jac⟩ := flow
    exact ⟨K,X,Y,one,price,initial,fun t x => (rate (inc t) x).mono sub,
      fun t h => right t (sub h),fun t => jac (inc t)⟩

set_option maxHeartbeats 9000000 in
/-- The same two-time displacement has weighted L² derivatives and
weighted pointwise derivatives throughout the first packet's window.
Either order of the two times is allowed. -/
theorem exists_parent_spatial_displacement_jets :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {T U a R B Bflow speed : ℝ} {f : Flow},
    0 < T → T ≤ U → 0 ≤ a → a ≤ 3/2 → 1 ≤ R → 0 ≤ speed →
    WeightedSeedStateClass f U a R B → HasSeedFlowDistortion f U Bflow →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space)) →
    (∀ (t : Icc (0:ℝ) T) x, ‖f.v t x‖ ≤ speed) →
    ∀ Φ : ℝ → Space ≃ₜ Space, (∀ x, Φ 0 x = x) →
    (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => Φ s x) (f.v t (Φ t x)) (Icc 0 T) (t:ℝ)) →
    let I := Icc (0:ℝ) T
    let ν := densityMeasure fun x => conjugatingWeight a R x^2
    let radius := (1+speed*T/R)^a
    let D := max 1 ‖spatialMatrixAction‖ * max 1 ‖spatialOperatorEntries‖
    let C := 10+Real.log D+max 0 B+max 0 Bflow+Real.log (1+T)+Real.log radius
    ∃ K H : ℝ, 1 ≤ K ∧ Real.log K ≤ Bflow ∧ 1 ≤ H ∧ Real.log H ≤ B ∧
      ∀ (s t : I) (m : ℕ),
        let W (x : Space) := Φ t ((Φ s).symm x)-x
        let J := ((1+speed*T/R)^(2*a)*(6*K^6))^(1/2:ℝ)
        let r := m+2
        let Z := iteratedFDeriv ℝ m W
        let M := max (|(t:ℝ)-(s:ℝ)| * (J*H)) ((r.factorial:ℝ)^2*Real.exp (40*C*(r:ℝ)^16))
        MemLp Z 2 ν ∧ lpNorm Z 2 ν ≤ M ∧ ∀ x, conjugatingWeight a R x*‖Z x‖ ≤ C₀*M := by
  obtain ⟨c,hc,embed⟩ := exists_weighted_spatial_tensor_sup (E := Space)
  refine ⟨c,hc,?_⟩
  intro T U a R B Bflow speed f ht sub ha hu hr sp state flow smooth cap Φ initial ode I ν radius D C
  obtain ⟨stateT,flowT⟩ := restrict_parent_state_and_flow state flow sub
  obtain ⟨K,H,oneK,logK,oneH,logH,lowest,high⟩ :=
    corrected_seed_two_time_spatial_class ht ha hu hr sp stateT smooth cap flowT Φ initial ode
  obtain ⟨Ψ,sx,sy,_,_,_,_,unique⟩ := exists_smooth_particles_on_corrected_state ht ha sp stateT smooth.fst cap
  have same (t : I) : Φ t = Ψ t := unique Φ initial ode t.property
  refine ⟨K,H,oneK,logK,oneH,logH,?_⟩
  intro s t m W J r Z M
  have fw : ContDiff ℝ ∞ (Ψ t : Space → Space) :=
    sx.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x : Space => ⟨t.property,mem_univ x⟩)
  have bw : ContDiff ℝ ∞ ((Ψ s).symm : Space → Space) :=
    sy.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x : Space => ⟨s.property,mem_univ x⟩)
  have sw : ContDiff ℝ ∞ W := by
    dsimp only [W]
    rw [same s,same t]
    exact (fw.comp bw).sub contDiff_id
  have non : 0 ≤ M := (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le).trans (le_max_right _ _)
  have bounds (j : ℕ) (hj : j ≤ 2) :
      MemLp (iteratedFDeriv ℝ (m+j) W) 2 ν ∧ lpNorm (iteratedFDeriv ℝ (m+j) W) 2 ν ≤ M := by
    cases ord : m+j with
    | zero =>
      obtain ⟨mem,size⟩ := lowest s t
      have sameNorm (x : Space) : ‖W x‖ = ‖iteratedFDeriv ℝ 0 W x‖ := norm_iteratedFDeriv_zero.symm
      have cW := sw.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl 0)
      have member := mem.congr_norm cW.aestronglyMeasurable (Eventually.of_forall sameNorm)
      refine ⟨member,?_⟩
      rw [← lpNorm_norm member.1]
      have normW : (fun x => ‖iteratedFDeriv ℝ 0 W x‖) = fun x => ‖W x‖ := funext (fun x => (sameNorm x).symm)
      rw [normW,lpNorm_norm mem.1]
      exact size.trans (le_max_left _ _)
    | succ k =>
      have hk : k < r := by dsimp only [r]; omega
      obtain ⟨mem,size⟩ := high r (by dsimp only [r]; omega) ⟨k,hk⟩ s t
      exact ⟨mem,size.trans (le_max_right _ _)⟩
  obtain ⟨member,capZ⟩ := bounds 0 (Nat.zero_le 2)
  refine ⟨member,capZ,?_⟩
  exact embed ha hu hr non sw m bounds

end ChaplyginBlowup.Seed
