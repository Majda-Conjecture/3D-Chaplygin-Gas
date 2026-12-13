import ChaplyginBlowup.AcousticFiniteFluxBudget
import ChaplyginBlowup.AcousticFluxEnergyMembership
import ChaplyginBlowup.AcousticFluxSlabCoefficients
import ChaplyginBlowup.CoherentSpatialTraceJets

/-! The flux inputs of (3.65) on the ordered variables of the original drive. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 14500000 in
/-- Construct the acoustic energy estimate's ordered variables and flux
inputs from the closed-time kinetic trace of the original drive. The
leading term has joint L² membership. Its numerical cost is handled
by the radial energy estimate, using the same highest-order variables. -/
theorem exists_original_acousticFluxEnergyInput_contDiffOne :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → ∀ {n b : ℕ}, 5 ≤ b → b ≤ n →
    ∀ {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
      (Y : AcousticDriveSolution T hT c v f J) (B W : List Space → Trace T EnergySpace),
    let m := n+1
    let I := Icc (0:ℝ) T
    let O := Prod.fst ⁻¹' Ioo (0:ℝ) T
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    ContDiffOn ℝ 1 c O → ContDiffOn ℝ 1 v O →
    (∀ k : List Space, k.length ≤ n+2 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => (c z)^3)) O) →
    (∀ k : List Space, k.length ≤ n+2 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => (c z)⁻¹)) O) →
    (∀ (j : Fin 3) (k : List Space), k.length ≤ n+2 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => v z j)) O) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => c (s,x))) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => v (s,x))) →
    (∀ (s : I) x, c (s,x) ∈ Icc P⁻¹ P) →
    (∀ s, HasSpatialWeakDerivativesTo (m+2) (fun l => B l s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (s,x)-1,v (s,x))) →
    (∀ s, HasSpatialWeakDerivativesTo m (fun l => W l s)) → W [] = Y.energyTrace →
    let A (k : ℕ) := P^(4*(k+1))*Real.exp (8*((k:ℝ)+1)^3)*((3:ℝ)^k*(1+‖spatialSobolevTraceSize B k‖))
    let S (k : ℕ) := (3:ℝ)^(k+1)*(Real.sqrt T*‖spatialSobolevTraceSize W k‖)
    let K := (2:ℝ)^(n+2)*C*(A (n+2)*S b+A b*S n)
    ∃ U : List Space → Variables ℝ, U [] = Y.state ∧
      (∀ l, l.length ≤ m → (U l).Sobolev τ ∧ W l (leftEndpoint hT.le) = 0) ∧
      (∀ l, MemLp (U l).kineticPair 2 μ) ∧
      (∀ l (s : I), (fun x => (U l).kineticPair (s,x)) =ᵐ[volume] W l s) ∧
      (∀ l d, l.length < m →
        IsSlabWeakSpatialDerivative (Ioo 0 T) d (U l).p (U (d::l)).p ∧
        IsSlabWeakSpatialDerivative (Ioo 0 T) d (U l).potential (U (d::l)).potential ∧
        ∀ j : Fin 3, IsSlabWeakSpatialDerivative (Ioo 0 T) d
          (fun z => (U l).q z j) (fun z => (U (d::l)).q z j)) ∧
      ∀ i : Fin (n+1) → Fin 3,
        let l := List.ofFn fun j => axis (i j)
        let B₁ := weakAcousticFluxGradientFirst i (fun z => scalarFluxMap (c z) (v z)) U
        let H (z : SpaceTime) := WithLp.toLp 2 (fun d => scalarFluxDerivativeRemainder i d c v U z)
        let e := ∑ d : Fin 3, vectorFluxDerivativeRemainder i d d c v U
        MemLp (weakAcousticScalarCommutator c v U l) 2 μ ∧ MemLp (B₁+H) 2 μ ∧
        (MemLp H 2 μ ∧ lpNorm H 2 μ ≤ 12*K) ∧ (MemLp e 2 μ ∧ lpNorm e 2 μ ≤ 6*K) := by
  obtain ⟨C,hC,hFlux⟩ := exists_weakAcousticFluxRemainders_bound_of_kineticTrace_contDiffOne
  refine ⟨C,hC,?_⟩
  intro T P hT hP n b hb hbn c f v J Y B W m I O τ μ hc hv hcWords hρWords hvWords hcS hvS hRange hB hB₀ hW hW₀ A S K
  obtain ⟨U,hU₀,hUS,hU,hRep,hDer⟩ := Y.exists_ordered_variables_of_kineticTrace W hW₀ hW
  have hZero : ∀ l, l.length ≤ m → W l (leftEndpoint hT.le) = 0 := by
    have hW₀Z : W [] (leftEndpoint hT.le) = 0 := by rw [hW₀,Y.zero_trace]
    have hZ : HasSpatialWeakDerivativesTo m (fun _ => (0 : EnergySpace)) := by
      intro _ _ _ φ
      simp
    exact fun l hl => (hW (leftEndpoint hT.le)).eq_of_base hZ hW₀Z l hl hl
  have hWords := memLp_acousticFluxCoefficient_words_of_finite_background_contDiffOne hT.le B hB hB₀
    (fun k hk => hcWords k (by dsimp only [m] at hk; omega))
    (fun j k hk => hvWords j k (by dsimp only [m] at hk; omega)) hcS hvS
  have hRem := hFlux hT hP hb hbn B W U hcWords hρWords hvWords hcS hvS hRange
    (fun s l d hl => hB s l d (by dsimp only [m]; omega))
    hB₀ (fun s l d hl => hW s l d (by dsimp only [m]; omega)) hU hRep
  refine ⟨U,hU₀,fun l hl => ⟨hUS l hl,hZero l hl⟩,hU,hRep,hDer,?_⟩
  intro i l B₁ H e
  obtain ⟨hComm,hFirst⟩ := memLp_acousticFluxEnergyTerms_of_bounded_words_contDiffOne i U
    hc hv hWords (fun j _ => hU j)
  obtain ⟨hH,he⟩ := hRem i
  exact ⟨hComm,hFirst.add hH.1,hH,he⟩


theorem exists_original_acousticFluxEnergyInput :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → ∀ {n b : ℕ}, 5 ≤ b → b ≤ n →
    ∀ {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
      (Y : AcousticDriveSolution T hT c v f J) (B W : List Space → Trace T EnergySpace),
    let m := n+1
    let I := Icc (0:ℝ) T
    let O := Prod.fst ⁻¹' Ioo (0:ℝ) T
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    ContDiffOn ℝ ∞ c O → ContDiffOn ℝ ∞ v O →
    (∀ s : I, ContDiff ℝ ∞ (fun x => c (s,x))) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => v (s,x))) →
    (∀ (s : I) x, c (s,x) ∈ Icc P⁻¹ P) →
    (∀ s, HasSpatialWeakDerivativesTo (m+2) (fun l => B l s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (s,x)-1,v (s,x))) →
    (∀ s, HasSpatialWeakDerivativesTo m (fun l => W l s)) → W [] = Y.energyTrace →
    let A (k : ℕ) := P^(4*(k+1))*Real.exp (8*((k:ℝ)+1)^3)*((3:ℝ)^k*(1+‖spatialSobolevTraceSize B k‖))
    let S (k : ℕ) := (3:ℝ)^(k+1)*(Real.sqrt T*‖spatialSobolevTraceSize W k‖)
    let K := (2:ℝ)^(n+2)*C*(A (n+2)*S b+A b*S n)
    ∃ U : List Space → Variables ℝ, U [] = Y.state ∧
      (∀ l, l.length ≤ m → (U l).Sobolev τ ∧ W l (leftEndpoint hT.le) = 0) ∧
      (∀ l, MemLp (U l).kineticPair 2 μ) ∧
      (∀ l (s : I), (fun x => (U l).kineticPair (s,x)) =ᵐ[volume] W l s) ∧
      (∀ l d, l.length < m →
        IsSlabWeakSpatialDerivative (Ioo 0 T) d (U l).p (U (d::l)).p ∧
        IsSlabWeakSpatialDerivative (Ioo 0 T) d (U l).potential (U (d::l)).potential ∧
        ∀ j : Fin 3, IsSlabWeakSpatialDerivative (Ioo 0 T) d
          (fun z => (U l).q z j) (fun z => (U (d::l)).q z j)) ∧
      ∀ i : Fin (n+1) → Fin 3,
        let l := List.ofFn fun j => axis (i j)
        let B₁ := weakAcousticFluxGradientFirst i (fun z => scalarFluxMap (c z) (v z)) U
        let H (z : SpaceTime) := WithLp.toLp 2 (fun d => scalarFluxDerivativeRemainder i d c v U z)
        let e := ∑ d : Fin 3, vectorFluxDerivativeRemainder i d d c v U
        MemLp (weakAcousticScalarCommutator c v U l) 2 μ ∧ MemLp (B₁+H) 2 μ ∧
        (MemLp H 2 μ ∧ lpNorm H 2 μ ≤ 12*K) ∧ (MemLp e 2 μ ∧ lpNorm e 2 μ ≤ 6*K) := by
  obtain ⟨C,hC,hBound⟩ := exists_original_acousticFluxEnergyInput_contDiffOne
  refine ⟨C,hC,?_⟩
  intro T P hT hP n b hb hbn c f v J Y B W m I O τ μ hc hv hcS hvS hRange
  have hO : IsOpen O := isOpen_Ioo.preimage continuous_fst
  have hρ := hc.inv (fun z hz =>
    ((inv_pos.mpr (zero_lt_two.trans_le hP)).trans_le (hRange ⟨z.1,Ioo_subset_Icc_self hz⟩ z.2).1).ne')
  exact hBound hT hP hb hbn Y B W (hc.of_le (by simp)) (hv.of_le (by simp))
    (fun k _ => (orderedDerivative_contDiffOn hO _ (hc.pow 3)).of_le (by simp))
    (fun k _ => (orderedDerivative_contDiffOn hO _ hρ).of_le (by simp))
    (fun j k _ => (orderedDerivative_contDiffOn hO _
      ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn hv)).of_le (by simp))
    hcS hvS hRange

end ChaplyginBlowup.Acoustic
