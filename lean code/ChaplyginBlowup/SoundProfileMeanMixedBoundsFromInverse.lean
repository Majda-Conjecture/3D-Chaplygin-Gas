import ChaplyginBlowup.SoundProfileMeanInverseBaseBudget
import ChaplyginBlowup.SoundProfileClosedMeanSupTimeWeight
import ChaplyginBlowup.SoundProfileMeanCoefficientBudget
import ChaplyginBlowup.PhysicalSobolevTraceFromOrderedJets

/-! Apply the physical inverse and both finite mixed estimates to one
mean and one force. The same cutoff and radius serve the two norms. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Ray DerivativeWeight
open Sobolev (angularFourierFactor)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 30000000 in
theorem exists_profileMean_mixedBounds_of_manuscriptInverse :
    ∃ Cemb : ℝ, 0 < Cemb ∧ ∀ {T P a R A r H Fc Bc Sfc : ℝ},
    0 < T → 2 ≤ P → 1 ≤ R → 2 ≤ A → 1 ≤ r → 0 ≤ H → 0 ≤ Fc → 0 ≤ Bc → 0 ≤ Sfc →
    ∀ (b k N a₀ dHigh : ℕ) (v : SpaceTime → Space) (c : SpaceTime → ℝ) (M G : SpaceTime → SoundState)
    (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (Ebg : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (U F : List Space → Trace T EnergySpace) (src : List Space → TimeL2 T EnergySpace),
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let χ := conjugatingWeight a R
    let z (y : SpaceTime) := energyPairMap (c y,v y)
    let u (y : SpaceTime) := χ y.2 • energyPairMap ((M y).snd,(M y).fst)
    let g (y : SpaceTime) := χ y.2 • energyPairMap ((G y).snd,(G y).fst)
    let coeff := weightedProfileMeanCoefficient a R z
    let J (l j : ℕ) (f : SpaceTime → AcousticFibre) (t : I) :=
      fun x => orderedWordJet axis (profileSlabTimeSlice T f j t) x l
    let grow (m : ℕ) := P^(dHigh*(m+1)^2)*Real.exp ((dHigh:ℝ)*((m:ℝ)+1)^5)
    let B (m : ℕ) := manuscriptBackgroundSobolevNorm m Bg Γ Ebg
    let C := 6*(1+3 * |a|)*H
    let C₀ := max 1 ((Real.sqrt 3)^k*Cemb) *
      (grow (k+b+2)*Real.sqrt T*((2:ℝ)^(k+b+2)*Fc+Bc*‖spatialSobolevTraceSize F (b+2)‖))
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ M S → ContDiffOn ℝ ∞ G S →
    (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) →
    (∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t)) →
    (∀ m, HasTimeL2SpatialWeakDerivativesTo m src) →
    (∀ t : I, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x => u (t,x)) →
    (∀ t : I, (F [] t : Space → AcousticFibre) =ᵐ[volume] fun x => g (t,x)) →
    (∀ᵐ t ∂timeMeasure T, (src [] t : Space → AcousticFibre) =ᵐ[volume] fun x => g (t,x)) →
    (∀ (t : I) x, profileSlabTimeSlice T u 1 t x = profileSlabTimeSlice T g 0 t x +
      ∑ j ∈ Finset.range (0+1), (0:ℕ).choose j • (profileSlabTimeSlice T (closedSoundSpatialOperator coeff) j t x)
        (profileSlabTimeSlice T u (0-j) t x,fderiv ℝ (profileSlabTimeSlice T u (0-j) t) x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) Bg Γ Ebg ≤ P^a₀ →
    (∀ m, b ≤ m → angularFourierFactor*‖spatialSobolevTraceSize U m‖ ≤
      grow m*(angularFourierFactor*weightedInverseSourceSobolevNorm src m+
        B m*(angularFourierFactor*weightedInverseSourceSobolevNorm src b))) →
    (∀ (t : I) l, l ≤ k+b+2 → MemLp (J l 0 g t) 2 volume ∧ lpNorm (J l 0 g t) 2 volume ≤ Fc*weight l A r) →
    (∀ m, b+2 ≤ m → m ≤ k+b+2 → B m ≤ Bc*weight m A r) →
    (∀ (t : I) j, j < N → ∀ l, l+j ≤ k → ∀ x, ‖J l j z t x‖ ≤ H*weight (l+j) A r) →
    (∀ (t : I) j, j < N → ∀ l, l+j+1 ≤ k →
      MemLp (J l j g t) 2 volume ∧ lpNorm (J l j g t) 2 volume ≤ Sfc*weight (l+j+1+(b+2)) A r ∧
      ∀ x, ‖J l j g t x‖ ≤ Sfc*weight (l+j+1+(b+2)) A r) →
    ∀ (t : I) j, j ≤ N → ∀ l, l+j ≤ k →
      let bound := ((Sfc+C₀)*(1+12*C*(N:ℝ))^j)*weight (l+j+(b+2)) A r
      MemLp (J l j u t) 2 volume ∧ lpNorm (J l j u t) 2 volume ≤ bound ∧
        ∀ x, ‖J l j u t x‖ ≤ bound := by
  obtain ⟨Cemb,hCemb,hSup⟩ := exists_profileMean_weightedSupFiniteTimeGrades_le_totalWeight
  refine ⟨Cemb,hCemb,?_⟩
  intro T P a R A r H Fc Bc Sfc hT hP hR hA hr hH hFc hBc hSfc b k N a₀ dHigh v c M G Bg Γ Ebg U F src
    I S χ z u g coeff J grow B C C₀ hv hc hM hG hU hF hsrc hRead hReadF hReadSrc hFirst hLow hHigh hSource hBkg hJet hForce
  have hsame : ∀ᵐ t ∂timeMeasure T, (src [] t : Space → AcousticFibre) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (F []) t : Space → AcousticFibre) := by
    filter_upwards [hReadSrc,ae_timeInterior T] with t ht htI
    have htI' : t ∈ I := Ioo_subset_Icc_self htI
    have he : projIcc 0 T hT.le t = (⟨t,htI'⟩ : I) := projIcc_of_mem _ htI'
    rw [traceExtension,he]
    exact ht.trans (hReadF ⟨t,htI'⟩).symm
  have hA₀ : 0 ≤ A := by linarith only [hA]
  have hP₀ : 0 ≤ P := by linarith only [hP]
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let Fc' := (2:ℝ)^(k+b+2)*Fc
  have hFc' : 0 ≤ Fc' := by dsimp only [Fc']; positivity
  let D := grow (k+b+2)*Real.sqrt T*(Fc'+Bc*‖spatialSobolevTraceSize F (b+2)‖)
  have hD : 0 ≤ D := by dsimp only [D,grow]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hC₀ : 0 ≤ C₀ := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hD
  have hC₂ : 2*H ≤ C := by
    dsimp only [C]
    apply mul_le_mul_of_nonneg_right _ hH
    linarith only [abs_nonneg a]
  have hg : ContDiffOn ℝ ∞ g S :=
    ((conjugatingWeight_contDiff a R).comp contDiff_snd).contDiffOn.smul
      (energyPairMap.contDiff.comp_contDiffOn (hG.snd.prodMk hG.fst))
  let g₀ (t : I) (x : Space) := g (t,x)
  have hG₀ (t : I) : profileSlabTimeSlice T g 0 t = g₀ t := by
    funext x
    simp only [g₀,profileSlabTimeSlice,iteratedDerivWithin_zero]
  have hg₀ (t : I) : ContDiff ℝ ∞ (g₀ t) := hG₀ t ▸ profileSlabTimeSlice_contDiff hT hg 0 t
  have hSourceSize (m : ℕ) (_ : b+2 ≤ m) (hm : m ≤ k+b+2) :
      ‖spatialSobolevTraceSize F m‖ ≤ Fc'*weight m A r := by
    have hGjet (t : I) (l : ℕ) (hl : l ≤ m) :
        let Q := fun x => orderedWordJet axis (g₀ t) x l
        MemLp Q 2 volume ∧ lpNorm Q 2 volume ≤ Fc*weight l A r := by
      dsimp only []
      rw [← hG₀ t]
      exact hSource t l (hl.trans hm)
    refine (norm_spatialSobolevTraceSize_le_of_orderedJetBounds hA₀ hr hFc m F g₀ hg₀ (hF m) hReadF hGjet).trans ?_
    calc
      _ ≤ (2:ℝ)^(k+b+2)*(Fc*weight m A r) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) (by unfold weight; positivity)
      _ = _ := by simp only [Fc',mul_assoc]
  have hBase := profileMean_spatialBaseBudget_of_manuscriptInverse hT hP hA₀ hr b k a₀ dHigh Bg Γ Ebg U F src
    hF hsrc hsame hLow hFc' hBc hHigh hSourceSize hBkg
  have hz : ContDiffOn ℝ ∞ z S := energyPairMap.contDiff.comp_contDiffOn (hc.prodMk hv)
  intro t j hj l hl
  let K (i : Option (Fin 3)) (d : ℕ) := profileSlabTimeSlice T (coeff i) d t
  have hCoeff (d : ℕ) (hd : d < N) (hd' : d ≤ k) :=
    weightedProfileMeanCoefficient_orderedJet_le_totalWeight (a := a) hT hR hA hr hH z hz d (k-d) t
      (fun m hm x => hJet t d hd m (by omega) x)
  have hLower (d : ℕ) (hd : d < N) (m : ℕ) (hm : m+d+1 ≤ k) (x : Space) :
      ‖orderedWordJet axis (K none d) x m‖ ≤ C*weight (m+d+1) A r :=
    (hCoeff d hd (by omega)).2 m (by omega) x
  have hPrincipal (d : ℕ) (hd : d < N) (i : Fin 3) (m : ℕ) (hm : m+d < k) (x : Space) :
      ‖orderedWordJet axis (K (some i) d) x m‖ ≤ C*weight (m+d) A r :=
    ((hCoeff d hd (by omega)).1 i m (by omega) x).trans
      (mul_le_mul_of_nonneg_right hC₂ (by unfold weight; positivity))
  have hD₂ : D ≤ C₀ := le_mul_of_one_le_left hD (le_max_left _ _)
  have hTopBase (m : ℕ) (hm : m ≤ k) :
      (Real.sqrt 3)^m*(Cemb*‖spatialSobolevTraceSize U (m+2)‖) ≤ C₀*weight (m+(b+2)) A r := by
    have hS : 1 ≤ Real.sqrt (3:ℝ) := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hMult : (Real.sqrt 3)^m*Cemb ≤ max 1 ((Real.sqrt 3)^k*Cemb) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hS hm) hCemb.le).trans (le_max_right _ _)
    have hAt := hBase m hm 2 le_rfl
    rw [show m+b+2 = m+(b+2) by omega] at hAt
    calc
      _ = ((Real.sqrt 3)^m*Cemb)*‖spatialSobolevTraceSize U (m+2)‖ := by ring
      _ ≤ max 1 ((Real.sqrt 3)^k*Cemb)*(D*weight (m+(b+2)) A r) :=
        mul_le_mul hMult hAt (norm_nonneg _) (zero_le_one.trans (le_max_left _ _))
      _ = _ := by change _ = (max 1 ((Real.sqrt 3)^k*Cemb)*D)*_; ring
  have hTrace₂ (m : ℕ) (hm : m ≤ k) : ‖spatialSobolevTraceSize U m‖ ≤ C₀*weight (m+(b+2)) A r := by
    have hAt := hBase m hm 0 (by decide)
    simp only [Nat.add_zero,show m+b+2 = m+(b+2) by omega] at hAt
    exact hAt.trans (mul_le_mul_of_nonneg_right hD₂ (by unfold weight; positivity))
  have h₂ := profileMean_weightedL2FiniteTimeGrades_le_totalWeight (a := a) hT hR₀ v c M G U N k (b+2) t 1
    hA₀ hr₀ hC hSfc hC₀ hv hc hM hG hRead hFirst hLower hPrincipal
    (fun d hd m hm => by
      have h := hForce t d hd m hm
      exact ⟨by simpa only [one_smul] using h.1,by simpa only [one_smul] using h.2.1⟩)
    (fun m hm => ⟨hU m t,by simpa only [abs_one,one_mul] using hTrace₂ m hm⟩)
  have hTop := hSup (a := a) hT hR₀ v c M G U N k (b+2) t 1 hA₀ hr₀ hC hSfc hC₀ hv hc hM hG hRead hFirst hLower hPrincipal
    (fun d hd m hm x => by simpa only [one_smul] using (hForce t d hd m hm).2.2 x)
    (fun m hm => ⟨hU (m+2),by simpa only [abs_one,one_mul] using hTopBase m hm⟩)
  obtain ⟨hMem,hNorm⟩ := h₂ j hj l hl
  simpa only [one_smul] using And.intro hMem (And.intro hNorm (hTop j hj l hl))

end ChaplyginBlowup.Acoustic
