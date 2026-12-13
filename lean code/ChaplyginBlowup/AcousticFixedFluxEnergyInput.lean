import ChaplyginBlowup.AcousticFiniteFluxEnergyInput

/-! The fixed-order flux remainder in the weak acoustic energy identity. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 22000000 in
/-- On the original kinetic trace, the lower flux remainder at order `n+1`
uses bounded actual coefficients through `n+2` and the same field through
`n`. The highest derivative is kept in the leading flux term. -/
theorem exists_original_fixedAcousticFluxEnergyInput_contDiffOne :
    ∀ {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (n : ℕ)
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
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
    (∀ (s : I) (w : List (Fin 3)), w.length ≤ n+2 → ∀ x,
      ‖orderedDerivative (w.map axis) (fun y => (c (s,y))^3) x‖ ≤ M ∧
      ‖orderedDerivative (w.map axis) (fun y => (c (s,y))⁻¹) x‖ ≤ M ∧
      ∀ j : Fin 3, ‖orderedDerivative (w.map axis) (fun y => v (s,y) j) x‖ ≤ M) →
    (∀ s, HasSpatialWeakDerivativesTo (m+2) (fun l => B l s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (s,x)-1,v (s,x))) →
    (∀ s, HasSpatialWeakDerivativesTo m (fun l => W l s)) → W [] = Y.energyTrace →
    let S := Real.sqrt T*‖spatialSobolevTraceSize W n‖
    let K := (2:ℝ)^(n+2)*M*S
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
  classical
  intro T M hT hM n c f v J Y B W m I O τ μ hc hv hcWords hρWords hvWords hcS hvS hCap hB hB₀ hW hW₀ S K
  obtain ⟨U,hU₀,hUS,hU,hRep,hDer⟩ := Y.exists_ordered_variables_of_kineticTrace W hW₀ hW
  have hZero : ∀ l, l.length ≤ m → W l (leftEndpoint hT.le) = 0 := by
    have hBase : W [] (leftEndpoint hT.le) = 0 := by rw [hW₀,Y.zero_trace]
    have hZ : HasSpatialWeakDerivativesTo m (fun _ => (0 : EnergySpace)) := by
      intro _ _ _ φ
      simp
    exact fun l hl => (hW (leftEndpoint hT.le)).eq_of_base hZ hBase l hl hl
  have hBwords := memLp_acousticFluxCoefficient_words_of_finite_background_contDiffOne hT.le B hB hB₀
    (fun k hk => hcWords k (by dsimp only [m] at hk; omega))
    (fun j k hk => hvWords j k (by dsimp only [m] at hk; omega)) hcS hvS
  have hTime : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) T := by
    change ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0:ℝ) T
    rw [timeMeasure,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hO : MeasurableSet O := measurableSet_Ioo.preimage measurable_fst
  have hOn : ∀ᵐ z ∂μ, z.1 ∈ Ioo (0:ℝ) T := Measure.quasiMeasurePreserving_fst.ae hTime
  have hWn (s : I) : HasSpatialWeakDerivativesTo n (fun l => W l s) :=
    fun l d hl => hW s l d (by dsimp only [m]; omega)
  have hNorm := (predecessor_traceToLp_spatialWord_bound hT.le W hWn).2 n le_rfl
  have hField (L : AcousticFibre →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
      (w : List (Fin 3)) (hw : w.length ≤ n) :
      let F (z : SpaceTime) := L ((U (w.map axis)).kineticPair z)
      MemLp F 2 μ ∧ lpNorm F 2 μ ≤ S := by
    intro F
    let l := w.map axis
    let g := traceToLp hT.le (W l)
    have hF : MemLp F 2 μ := L.comp_memLp' (hU l)
    have hSlices : ∀ᵐ t ∂τ, eLpNorm (fun x => F (t,x)) 2 (volume : Measure Space) ≤ ‖g t‖ₑ := by
      filter_upwards [traceToLp_ae hT.le (W l),hTime] with t ht hi
      let s : I := ⟨t,Ioo_subset_Icc_self hi⟩
      change g t = W l (projIcc 0 T hT.le t) at ht
      rw [ht,projIcc_of_mem hT.le s.property,Lp.enorm_def]
      apply eLpNorm_mono_ae
      filter_upwards [hRep l s] with x hx
      change ‖L ((U l).kineticPair (s,x))‖ ≤ ‖W l s x‖
      rw [hx]
      simpa only [one_mul] using L.le_of_opNorm_le hL (W l s x)
    exact ⟨hF,(memLp_and_norm_le_of_spatial_slices hF.1 g hSlices).2.trans (hNorm.2 w hw)⟩
  have hCoefficient (a : SpaceTime → ℝ)
      (ha : ∀ k : List Space, k.length ≤ n+2 → ContDiffOn ℝ 1
        (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) a) O)
      (haCap : ∀ (s : I) (w : List (Fin 3)), w.length ≤ n+2 → ∀ x,
        ‖orderedDerivative (w.map axis) (fun y => a (s,y)) x‖ ≤ M)
      (w : List (Fin 3)) (hw : w.length ≤ n+2) :
      let A := orderedDerivative (w.map fun j => ((0,axis j) : SpaceTime)) a
      AEStronglyMeasurable A μ ∧ ∀ᵐ z ∂μ, ‖A z‖ ≤ M := by
    intro A
    have hA : ContinuousOn A O := by
      simpa only [A,List.map_map,Function.comp_def] using
        (ha (w.map axis) (by simpa only [List.length_map] using hw)).continuousOn
    have hMeas := hA.measurable_piecewise (continuousOn_const (c := (0:ℝ))) hO
    refine ⟨hMeas.aestronglyMeasurable.congr (hOn.mono fun z hz =>
      piecewise_eq_of_mem O A (fun _ => 0) hz),?_⟩
    filter_upwards [hOn] with z hz
    let s : I := ⟨z.1,Ioo_subset_Icc_self hz⟩
    have hEquality := congrFun (orderedFluxSlice_eq_of_differentiable_words isOpen_Ioo hz
      (w.map axis) (fun k hk => (ha k (by rw [List.length_map] at hk; omega)).differentiableOn
        (by norm_num))) z.2
    rw [List.map_map] at hEquality
    change orderedDerivative (w.map axis) (fun y => a (s,y)) z.2 = A z at hEquality
    rw [← hEquality]
    exact haCap s w hw z.2
  let Fp := WithLp.fstL 2 ℝ ℝ Space
  let Fq (j : Fin 3) := (EuclideanSpace.proj j : Space →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ ℝ Space)
  have hFp : ‖Fp‖ ≤ 1 := Fp.opNorm_le_bound zero_le_one fun z => by
    change ‖z.fst‖ ≤ 1*‖z‖
    simpa only [one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) z
  have hFq (j : Fin 3) : ‖Fq j‖ ≤ 1 := (Fq j).opNorm_le_bound zero_le_one fun z => by
    change ‖z.snd j‖ ≤ 1*‖z‖
    simpa only [one_mul] using (PiLp.norm_apply_le z.snd j).trans
      (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) z)
  refine ⟨U,hU₀,fun l hl => ⟨hUS l hl,hZero l hl⟩,hU,hRep,hDer,?_⟩
  intro i l B₁ H e
  obtain ⟨hComm,hFirst⟩ := memLp_acousticFluxEnergyTerms_of_bounded_words_contDiffOne i U
    hc hv hBwords (fun j _ => hU j)
  have hS : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hRemainders := weakAcousticFluxRemainder_L2_bounds (T := T) (K := K) i c v U
    (fun d => weakFluxDerivativeRemainder_L2_bound_of_uniform hM hS i d (fun z => (c z)^3)
      (fun l z => (U l).p z) (hCoefficient _ hcWords (fun s w hw x => (hCap s w hw x).1)) (hField Fp hFp))
    (fun d j => weakFluxDerivativeRemainder_L2_bound_of_uniform hM hS i d (fun z => v z j)
      (fun l z => (U l).q z j) (hCoefficient _ (hvWords j) (fun s w hw x => (hCap s w hw x).2.2 j)) (hField (Fq j) (hFq j)))
    (fun d => weakFluxDerivativeRemainder_L2_bound_of_uniform hM hS i d (fun z => (c z)⁻¹)
      (fun l z => (U l).q z d) (hCoefficient _ hρWords (fun s w hw x => (hCap s w hw x).2.1)) (hField (Fq d) (hFq d)))
    (fun d => weakFluxDerivativeRemainder_L2_bound_of_uniform hM hS i d (fun z => v z d)
      (fun l z => (U l).p z) (hCoefficient _ (hvWords d) (fun s w hw x => (hCap s w hw x).2.2 d)) (hField Fp hFp))
  exact ⟨hComm,hFirst.add hRemainders.1.1,hRemainders⟩

end ChaplyginBlowup.Acoustic
