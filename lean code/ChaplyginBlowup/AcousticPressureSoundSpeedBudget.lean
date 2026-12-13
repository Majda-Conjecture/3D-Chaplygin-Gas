import ChaplyginBlowup.AcousticActualPressureBudget
import ChaplyginBlowup.PositiveCoefficientPowers
import ChaplyginBlowup.SmoothSpatialL2Jets
import ChaplyginBlowup.LocalSobolevTwo
import ChaplyginBlowup.PiolaCoefficientPerturbationJets

/-! Quantify the pressure projection with the original positive sound
speed. The density perturbation in the commutator is exactly c⁻¹-1. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Sobolev VectorPotential

set_option maxHeartbeats 4700000 in
theorem norm_inverseSoundDensity_slabMultiplier_le {T P : ℝ} (hP : 0 ≤ P)
    (c : SpaceTime → ℝ) (hRange : ∀ z, 0 ≤ c z ∧ c z ≤ P)
    (hMem : MemLp (fun z : SpaceTime =>
      densityOperator (fun x => ((c (z.1,x))⁻¹)⁻¹) z.2) ∞ (labelSlabMeasure T)) :
    ‖spaceFirstSlabMultiplier hMem‖ ≤ P := by
  have hPoint : ∀ᵐ z ∂labelSlabMeasure T,
      ‖densityOperator (fun x => ((c (z.1,x))⁻¹)⁻¹) z.2‖ ≤ P := by
    apply Eventually.of_forall
    intro z
    change ‖((c z)⁻¹)⁻¹ • (1:Space →L[ℝ] Space)‖ ≤ P
    rw [inv_inv,norm_smul,Real.norm_of_nonneg (hRange z).1,norm_one,mul_one]
    exact (hRange z).2
  apply ContinuousLinearMap.opNorm_le_bound _ hP
  intro w
  obtain ⟨f,rfl⟩ := (spaceFirstSlabEquiv T).surjective w
  simp only [spaceFirstSlabMultiplier_apply,LinearIsometryEquiv.norm_map]
  exact (boundedL2Multiplier hMem).le_of_opNorm_le (boundedL2Multiplier_norm_le hMem hP hPoint) f

set_option maxHeartbeats 8500000 in
theorem inverseSoundDensity_coefficient_bounds {P N₀ N₁ : ℝ} (hP : 2 ≤ P)
    {b m : ℕ} (hb : 0 < b) (hbm : b ≤ m) {c : Space → ℝ}
    (hRange : ∀ x, c x ∈ Icc P⁻¹ P) (hc : ContDiff ℝ ∞ c)
    (hN₀ : 0 < N₀) (hN₁ : 0 < N₁)
    (hMem : ∀ j ≤ m, MemLp (iteratedFDeriv ℝ j (fun x => c x-1)) 2 (volume : Measure Space))
    (hLow : ∀ j ≤ b, lpNorm (iteratedFDeriv ℝ j (fun x => c x-1)) 2 volume ≤ N₀)
    (hHigh : ∀ j ≤ m, lpNorm (iteratedFDeriv ℝ j (fun x => c x-1)) 2 volume ≤ N₁) :
    let ρ (x : Space) := (c x)⁻¹
    let d (l : List Space) := orderedDerivative l (fun x => ρ x-1)
    let B (j : ℕ) := P^(4*(j+1))*Real.exp (8*((j:ℝ)+1)^3)
    ContDiff ℝ ∞ ρ ∧ (∀ l : List Space, l.length ≤ m → MemLp (d l) 2 (volume : Measure Space)) ∧
    (∀ J : List (Fin 3), J.length ≤ b → lpNorm (d (J.map axis)) 2 volume ≤ B b*N₀) ∧
    ∀ J : List (Fin 3), J.length ≤ m → lpNorm (d (J.map axis)) 2 volume ≤ B m*N₁ := by
  intro ρ d B
  have hc₀ (x : Space) : 0 < c x :=
    (inv_pos.mpr (zero_lt_two.trans_le hP)).trans_le (hRange x).1
  have hSmooth : ContDiff ℝ ∞ ρ := hc.inv (fun x => (hc₀ x).ne')
  have hPower {k : ℕ} (hk : 0 < k) (hkm : k ≤ m) {N : ℝ} (hN : 0 < N)
      (h : ∀ j ≤ k, lpNorm (iteratedFDeriv ℝ j (fun x => c x-1)) 2 volume ≤ N)
      (J : List (Fin 3)) (hJ : J.length ≤ k) :
      MemLp (d (J.map axis)) 2 (volume : Measure Space) ∧ lpNorm (d (J.map axis)) 2 volume ≤ B k*N := by
    have ht := lpNorm_positiveSound_power_coordinates (p := (-1:ℝ)) (by norm_num)
      hP hc hRange hk hN (fun j hj => hMem j (hj.trans hkm)) h J hJ
    simpa only [B,d,ρ,Real.rpow_neg_one] using ht
  have hm := hb.trans_le hbm
  exact ⟨hSmooth,orderedDerivative_memLp_of_spatial_coordinates (hSmooth.sub contDiff_const)
      (fun J hJ => (hPower hm le_rfl hN₁ hHigh J hJ).1),
    fun J hJ => (hPower hb hbm hN₀ hLow J hJ).2,fun J hJ => (hPower hm le_rfl hN₁ hHigh J hJ).2⟩

set_option maxHeartbeats 6500000 in
theorem exists_densityOperator_fixedDerivativeCap :
    ∃ C : ℝ, 0 < C ∧
    ∀ {b : ℕ} {N : ℝ} {ρ : Space → ℝ}, 0 ≤ N → ContDiff ℝ ∞ ρ →
      let d (J : List (Fin 3)) := orderedDerivative (J.map axis) (fun x => ρ x-1)
      (∀ J, J.length ≤ b+2 → MemLp (d J) 2 (volume : Measure Space) ∧ lpNorm (d J) 2 volume ≤ N) →
      ∀ J : List (Fin 3), J ≠ [] → J.length ≤ b → ∀ x,
        ‖orderedDerivative (J.map axis) (densityOperator ρ) x‖ ≤ C*N := by
  obtain ⟨C,hC,hS⟩ := exists_scalar_sup_bound_of_two_derivatives
  refine ⟨12*C,by positivity,?_⟩
  intro b N ρ hN hρ d hNorm J hJ hLen x
  let g := d J
  have hg : ContDiff ℝ ∞ g := contDiffOn_univ.mp
    (orderedDerivative_contDiffOn isOpen_univ (J.map axis) (hρ.sub contDiff_const).contDiffOn)
  have h₁ (i : Fin 3) : partialDerivative g i = d (i::J) := rfl
  have h₂ (i : Fin 3) : partialDerivative (partialDerivative g i) i = d (i::i::J) := rfl
  have h0 := hNorm J (by omega)
  have h1 (i : Fin 3) := hNorm (i::J) (by simp only [List.length_cons]; omega)
  have h2 (i : Fin 3) := hNorm (i::i::J) (by simp only [List.length_cons]; omega)
  have hSob := hS g hg h0.1 (fun i => by rw [h₁]; exact (h1 i).1)
    (fun i => by rw [h₂]; exact (h2 i).1) x
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Space →L[ℝ] Space)
  have hEq : orderedDerivative (J.map axis) (densityOperator ρ) x =
      L (orderedDerivative (J.map axis) ρ x) :=
    orderedDerivative_map isOpen_univ (J.map axis) L hρ.contDiffOn (mem_univ x)
  have hOff : orderedDerivative (J.map axis) ρ x = g x := by
    symm
    change orderedDerivative (J.map axis) (fun z => ρ z-1) x = _
    have hMap : J.map axis ≠ [] := fun h => hJ (List.map_eq_nil_iff.mp h)
    rw [orderedDerivative_sub isOpen_univ (J.map axis) hρ.contDiffOn contDiffOn_const (mem_univ x),
      orderedDerivative_const_nonempty (1:ℝ) (J.map axis) hMap]
    change orderedDerivative (J.map axis) ρ x - 0 = orderedDerivative (J.map axis) ρ x
    exact sub_zero _
  rw [hEq,hOff]
  change ‖g x • (1:Space →L[ℝ] Space)‖ ≤ _
  rw [norm_smul,norm_one,mul_one]
  calc
    _ ≤ _ := hSob
    _ ≤ C*∑ _i : Fin 3, (N+2*N+N) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Finset.sum_le_sum
      intro i _
      rw [h₂ i,h₁ i]
      exact add_le_add (add_le_add h0.2 (mul_le_mul_of_nonneg_left (h1 i).2 (by norm_num))) (h2 i).2
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      ring

set_option maxHeartbeats 13000000 in
theorem exists_tame_acousticPressure_of_soundSpeed :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T κ P : ℝ} (hP : 2 ≤ P) {n b m : ℕ} (hb : 4 ≤ b) (hbm : b < m) (hmn : m ≤ n)
      (c : SpaceTime → ℝ), let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
    (∀ t x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
      (H : ∀ l : List Space, MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T))
      {S : Variables ℝ} {F : spaceFirstL2 T} (Y : AcousticPressureSpatialData T n κ ρ hρ H S F),
    let M (j : List Space) := spaceFirstSlabMultiplier (H j)
    let V := Y.raw-Y.gradient
    ∀ {N₀ N₁ L U : ℝ}, 0 < N₀ → 0 < N₁ → 0 ≤ L → 0 ≤ U →
      (∀ j ≤ b, spatialWordMaximum V j ≤ L) →
      (∀ j ≤ m-1, spatialWordMaximum V j ≤ U) →
      (∀ᵐ t ∂timeMeasure T,
        let f (x : Space) := c (t,x)-1
        ContDiff ℝ ∞ (fun x : Space => c (t,x)) ∧
        (∀ j ≤ m, MemLp (iteratedFDeriv ℝ j f) 2 (volume : Measure Space)) ∧
        (∀ j ≤ b, lpNorm (iteratedFDeriv ℝ j f) 2 volume ≤ N₀) ∧
        ∀ j ≤ m, lpNorm (iteratedFDeriv ℝ j f) 2 volume ≤ N₁) →
      let B (j : ℕ) := P^(4*(j+1))*Real.exp (8*((j:ℝ)+1)^3)
      let K := C*(2:ℝ)^m*((B m*N₁)*((3:ℝ)^(b+1)*L)+(B b*N₀)*((3:ℝ)^m*U))
      ∀ i : Fin m → Fin 3, let l := (List.ofFn i).map axis
        ‖spatialWeakCommutator M V l‖ ≤ K ∧
        κ*‖Y.gradient l‖ ≤ P*‖Y.raw l‖+K ∧
        ∀ hInv : MemLp (fun z : SpaceTime => densityOperator (fun x => (ρ z.1 x)⁻¹) z.2)
          ∞ (labelSlabMeasure T), ‖spaceFirstSlabMultiplier hInv (spatialWeakCommutator M V l)‖ ≤ P*K := by
  obtain ⟨C,hC,hBound⟩ := exists_tame_acousticPressure_commutator_bound
  refine ⟨C,hC,?_⟩
  intro T κ P hP n b m hb hbm hmn c ρ hRange hρ H S F Y M V N₀ N₁ L U
    hN₀ hN₁ hL hU hVL hVH hSound B K i l
  have hPpos : 0 < P := zero_lt_two.trans_le hP
  have hc₀ (t : ℝ) (x : Space) : 0 < c (t,x) :=
    (inv_pos.mpr hPpos).trans_le (hRange t x).1
  have hρBd : ∀ᵐ z ∂labelSlabMeasure T, ‖densityOperator (ρ z.1) z.2‖ ≤ P := by
    apply Eventually.of_forall
    intro z
    change ‖(c (z.1,z.2))⁻¹ • (1:Space →L[ℝ] Space)‖ ≤ P
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hc₀ z.1 z.2).le),norm_one,mul_one]
    simpa only [inv_inv] using
      ((inv_le_inv₀ (hc₀ z.1 z.2) (inv_pos.mpr hPpos)).mpr (hRange z.1 z.2).1)
  have hB (k : ℕ) : 0 < B k := by
    dsimp only [B]
    exact mul_pos (pow_pos hPpos _) (Real.exp_pos _)
  have hEst := hBound hb hbm hmn Y hPpos.le (mul_pos (hB b) hN₀) (mul_pos (hB m) hN₁).le
    hL hU hρBd hVL hVH
  suffices h : ‖spatialWeakCommutator M V l‖ ≤ K ∧ κ*‖Y.gradient l‖ ≤ P*‖Y.raw l‖+K by
    refine ⟨h.1,h.2,?_⟩
    intro hInv
    have hN := norm_inverseSoundDensity_slabMultiplier_le hPpos.le c
      (fun z => ⟨(hc₀ z.1 z.2).le,(hRange z.1 z.2).2⟩) hInv
    exact ((spaceFirstSlabMultiplier hInv).le_of_opNorm_le hN _).trans (mul_le_mul_of_nonneg_left h.1 hPpos.le)
  apply hEst _ i
  filter_upwards [hSound] with t ht
  obtain ⟨hc,hMem,hLow,hHigh⟩ := ht
  exact inverseSoundDensity_coefficient_bounds hP (by omega) hbm.le (hRange t) hc hN₀ hN₁
    hMem hLow hHigh

end ChaplyginBlowup.Acoustic
