import ChaplyginBlowup.AcousticExternalForcingJets
import ChaplyginBlowup.ConjugatingWeight
import ChaplyginBlowup.WeightedInversePhysicalNorm
import ChaplyginBlowup.ManuscriptFourierTimeNorm
import ChaplyginBlowup.ScaledSpatialJetGraph

/-! Identify the source norm in the weighted inverse with the Fourier
Sobolev norm of the original weighted mass and momentum sources. -/

noncomputable section

open Finset Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private def forceCoordinate : Option (Fin 3) → AcousticFibre →L[ℝ] ℂ
  | none => Complex.ofRealCLM.comp (WithLp.fstL 2 ℝ ℝ Space)
  | some i => Complex.ofRealCLM.comp
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ ℝ Space))

/-- The physical source coordinate used by the scalar-vector Fourier norm. -/
abbrev physicalForceCoordinate (i : Option (Fin 3)) : AcousticFibre →L[ℝ] ℂ := forceCoordinate i

private theorem forceCoordinate_norm_sq (z : AcousticFibre) :
    ∑ i : Option (Fin 3), ‖forceCoordinate i z‖^2 = ‖z‖^2 := by
  rw [Fintype.sum_option,WithLp.prod_norm_sq_eq_of_L2,EuclideanSpace.real_norm_sq_eq z.snd]
  change ‖(z.fst:ℂ)‖^2+(∑ i : Fin 3, ‖((z.snd i : ℝ):ℂ)‖^2) =
    ‖z.fst‖^2+∑ i : Fin 3, (z.snd i)^2
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]

private theorem force_L2_norm_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} (f : Lp E 2 μ) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

set_option maxHeartbeats 1500000 in
private theorem sum_Lp_coordinate_norm_sq_of_ae
    {X E K : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {μ : Measure X} (u : Lp E 2 μ) (v : Option (Fin 3) → Lp K 2 μ)
    (h : ∀ᵐ x ∂μ, (∑ i, ‖v i x‖^2) = ‖u x‖^2) : (∑ i, ‖v i‖^2) = ‖u‖^2 := by
  have hInt (i : Option (Fin 3)) : Integrable (fun x => ‖v i x‖^2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) (v i) (v i)
  calc
    (∑ i, ‖v i‖^2) = ∑ i, ∫ x, ‖v i x‖^2 ∂μ := sum_congr rfl (fun i _ => force_L2_norm_sq (v i))
    _ = ∫ x, ∑ i, ‖v i x‖^2 ∂μ := (integral_finsetSum _ (fun i _ => hInt i)).symm
    _ = ∫ x, ‖u x‖^2 ∂μ := integral_congr_ae h
    _ = ‖u‖^2 := (force_L2_norm_sq u).symm

set_option maxHeartbeats 9700000 in
/-- The acoustic coordinate realization of the manuscript's scaled Fourier
Sobolev norm on the same physical field. -/
theorem exists_scaledAcousticSpatialJet_fourier {freq : ℝ} (hf : 0 < freq) (m : ℕ)
    (U : List Space → EnergySpace) (hU : HasSpatialWeakDerivativesTo m U) :
    let A (i : Option (Fin 3)) := (forceCoordinate i).compLpL 2 (volume : Measure Space)
    ∃ G : Option (Fin 3) → Sobolev.SpatialL2,
      (∀ i, Sobolev.IsAngularWeightedTransform m freq (A i (U [])) (G i)) ∧
      ‖Sobolev.scaledSpatialJetGraph_of_weakWords hf U hU‖^2 = ∑ i, ‖G i‖^2 := by
  intro A
  let W (i : Option (Fin 3)) (l : List Space) := A i (U l)
  have hW (i : Option (Fin 3)) : HasSpatialWeakDerivativesTo m (W i) :=
    fun l e hl => (hU l e hl).compLpL (forceCoordinate i)
  choose G hG hNorm using fun i =>
    Sobolev.exists_angularScaledWeightedTransform_of_weakCoordinateJets hf m (W i) (hW i)
  refine ⟨G,hG,?_⟩
  have hEnergy (l : List Space) : (∑ i, ‖W i l‖^2) = ‖U l‖^2 := by
    apply sum_Lp_coordinate_norm_sq_of_ae
    filter_upwards [ae_all_iff.mpr (fun i => (forceCoordinate i).coeFn_compLpL (U l))] with x h
    have he (i : Option (Fin 3)) : W i l x = forceCoordinate i (U l x) := h i
    simp only [he]
    exact forceCoordinate_norm_sq (U l x)
  let C (k : ℕ) := Sobolev.angularFourierFactor^2*(m.choose k:ℝ)*(freq⁻¹^k)^2
  let word (w : Sobolev.SpatialJetIndex m) := (List.ofFn w.2).map axis
  have hF (i : Option (Fin 3)) :
      ‖G i‖^2 = ∑ w : Sobolev.SpatialJetIndex m, C w.1.val*‖W i (word w)‖^2 := by
    rw [hNorm i,Fintype.sum_sigma]
    rw [← Fin.sum_univ_eq_sum_range (fun k => (m.choose k:ℝ)*(freq⁻¹^2)^k*
      ∑ I : Fin k → Fin 3, ‖W i (List.ofFn (fun j => axis (I j)))‖^2) (m+1),Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    rw [← mul_assoc,Finset.mul_sum]
    apply sum_congr rfl
    intro I _
    dsimp only [C,word]
    have hPow : (freq⁻¹^2)^k.val = (freq⁻¹^k.val)^2 := by
      rw [← pow_mul,← pow_mul,Nat.mul_comm 2 k.val]
    rw [List.map_ofFn,hPow]
    simp only [Function.comp_def]
    ring
  calc
    _ = ∑ w : Sobolev.SpatialJetIndex m, C w.1.val*‖U (word w)‖^2 :=
      Sobolev.norm_sq_scaledSpatialJetGraph_of_weakWords hf U hU
    _ = ∑ w : Sobolev.SpatialJetIndex m, ∑ i, C w.1.val*‖W i (word w)‖^2 := by
      simp only [← Finset.mul_sum,hEnergy]
    _ = ∑ i, ∑ w : Sobolev.SpatialJetIndex m, C w.1.val*‖W i (word w)‖^2 := sum_comm
    _ = _ := sum_congr rfl fun i _ => (hF i).symm

set_option maxHeartbeats 16000000 in
theorem exists_weightedInverseSourceSobolevNorm_fourier {T : ℝ} (m : ℕ)
    (J : List Space → TimeL2 T EnergySpace) (hJ : HasTimeL2SpatialWeakDerivativesTo m J) :
    let L (i : Option (Fin 3)) := forceCoordinate i
    let A (i : Option (Fin 3)) := (L i).compLpL 2 (volume : Measure Space)
    ∃ G : Option (Fin 3) → TimeL2 T Sobolev.SpatialL2,
      (∀ i, ∀ᵐ t ∂timeMeasure T, Sobolev.IsWeightedTransform m (A i (J [] t)) (G i t)) ∧
      (weightedInverseSourceSobolevNorm J m)^2 = ∑ i, ‖G i‖^2 := by
  intro L A
  let W (i : Option (Fin 3)) (l : List Space) := (A i).compLpL 2 (timeMeasure T) (J l)
  have hW (i : Option (Fin 3)) : HasTimeL2SpatialWeakDerivativesTo m (W i) :=
    hJ.map (A i) (fun _ _ _ h => h.compLpL (L i))
  choose G hG hNorm using fun i => Sobolev.exists_weightedTransform_timeL2_of_weakCoordinateJets m (W i) (hW i)
  refine ⟨G,?_,?_⟩
  · intro i
    filter_upwards [hG i,(A i).coeFn_compLpL (J [])] with t hg h
    change W i [] t = A i (J [] t) at h
    rwa [h] at hg
  · have hEnergy (l : List Space) : (∑ i, ‖W i l‖^2) = ‖J l‖^2 := by
      apply sum_Lp_coordinate_norm_sq_of_ae
      filter_upwards [ae_all_iff.mpr (fun i => (A i).coeFn_compLpL (J l))] with t h
      have he (i : Option (Fin 3)) : W i l t = A i (J l t) := h i
      simp only [he]
      apply sum_Lp_coordinate_norm_sq_of_ae
      filter_upwards [ae_all_iff.mpr (fun i => (L i).coeFn_compLpL (J l t))] with x h
      have he (i : Option (Fin 3)) : A i (J l t) x = L i (J l t x) := h i
      simp only [he]
      exact forceCoordinate_norm_sq (J l t x)
    have hFourier (i : Option (Fin 3)) :
        ‖G i‖^2 = ∑ k ∈ range (m+1), (m.choose k:ℝ)*
          ∑ I : Fin k → Fin 3, ‖W i ((List.ofFn I).map axis)‖^2 := by
      simpa only [List.map_ofFn,Function.comp_def] using hNorm i
    unfold weightedInverseSourceSobolevNorm
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))]
    symm
    calc
      (∑ i, ‖G i‖^2) = ∑ k ∈ range (m+1), (m.choose k:ℝ)*
          ∑ I : Fin k → Fin 3, ∑ i, ‖W i ((List.ofFn I).map axis)‖^2 := by
        simp_rw [hFourier,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro k _
        exact sum_comm
      _ = _ := by simp only [hEnergy]

set_option maxHeartbeats 10000000 in
theorem exists_originalWeightedForce_spatialJets {T a R : ℝ} (n : ℕ)
    (f : SpaceTime → ℝ) (F : SpaceTime → Space)
    (u g : TimeL2 T Sobolev.SpatialL2) (v k : Fin 3 → TimeL2 T Sobolev.SpatialL2)
    (hu : ∀ᵐ t ∂timeMeasure T, Sobolev.IsWeightedTransform n (u t) (g t))
    (hv : ∀ i, ∀ᵐ t ∂timeMeasure T, Sobolev.IsWeightedTransform n (v i t) (k i t))
    (hf : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      u t x = ((conjugatingWeight a R x*f (t,x) : ℝ):ℂ))
    (hF : ∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      v i t x = (((conjugatingWeight a R x • F (t,x)) i : ℝ):ℂ)) :
    let A (i : Option (Fin 3)) := (forceCoordinate i).compLpL 2 (volume : Measure Space)
    ∃ J : List Space → TimeL2 T EnergySpace, HasTimeL2SpatialWeakDerivativesTo n J ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) ∧
      ∀ m ≤ n, ∃ G : Option (Fin 3) → TimeL2 T Sobolev.SpatialL2,
        (∀ i, ∀ᵐ t ∂timeMeasure T, Sobolev.IsWeightedTransform m (A i (J [] t)) (G i t)) ∧
        (weightedInverseSourceSobolevNorm J m)^2 = ∑ i, ‖G i‖^2 := by
  intro A
  let fw (z : SpaceTime) := conjugatingWeight a R z.2*f z
  let Fw (z : SpaceTime) := conjugatingWeight a R z.2 • F z
  obtain ⟨J,hJ,hRep,_⟩ := exists_externalAcousticForce_spatialJets n fw Fw u g v k hu hv hf hF
  refine ⟨J,hJ,hRep,fun m hm => ?_⟩
  exact exists_weightedInverseSourceSobolevNorm_fourier m J (fun l e hl => hJ l e (hl.trans_le hm))

/-- The scalar and vector terms are taken from the same original source.
The time-L² norm of its spatial Fourier representatives uses the exact angular factor. -/
theorem exists_weightedInverseSourceSobolevNorm_angular {T : ℝ} (m : ℕ)
    (X : List Space → TimeL2 T EnergySpace) (hX : HasTimeL2SpatialWeakDerivativesTo m X) :
    let A (i : Option (Fin 3)) := (forceCoordinate i).compLpL 2 (volume : Measure Space)
    ∃ H : Option (Fin 3) → TimeL2 T Sobolev.SpatialL2,
      (∀ i, ∀ᵐ t ∂timeMeasure T, Sobolev.IsAngularWeightedTransform m 1 (A i (X [] t)) (H i t)) ∧
      Real.sqrt (∑ i, ‖H i‖^2) = Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm X m := by
  intro A
  obtain ⟨G,hG,hNorm⟩ := exists_weightedInverseSourceSobolevNorm_fourier m X hX
  let H (i : Option (Fin 3)) := Sobolev.angularFrequencyChange.compLpL 2 (timeMeasure T) (G i)
  refine ⟨H,?_,?_⟩
  · intro i
    filter_upwards [hG i,Sobolev.angularFrequencyChange.coeFn_compLpL (G i)] with t ht hi
    change H i t = Sobolev.angularFrequencyChange (G i t) at hi
    rw [hi]
    exact ht.isAngularWeightedTransform
  · have he (i : Option (Fin 3)) : ‖H i‖ = Sobolev.angularFourierFactor*‖G i‖ :=
      Sobolev.norm_angularFrequencyChange_timeL2 (G i)
    simp_rw [he,mul_pow]
    rw [← mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq Sobolev.angularFourierFactor_pos.le,
      ← hNorm,Real.sqrt_sq (weightedInverseSourceSobolevNorm_nonneg X m)]

end ChaplyginBlowup.Acoustic
