import ChaplyginBlowup.SoundProfileMeanConjugatedForceBudget
import ChaplyginBlowup.SoundProfileMeanMixedBoundsFromInverse
import ChaplyginBlowup.AcousticPredecessorPressureSource
import ChaplyginBlowup.SoundProfileMeanPhysicalArray
import ChaplyginBlowup.SoundProfileMeanDerivativeLoss

/-! The actual mean from the Chapter 3 inverse has a single physical
derivative-weight budget uniform in spatial order. The force and its
trace are the original angular average at the same radius. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Angle Ray TimeSobolev DerivativeWeight
open Sobolev (angularFourierFactor)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 42500000 in
theorem exists_profileMean_uniformPhysicalMixedBounds_of_actualInverse :
    ∃ Cs Cd Cemb : ℝ, 0 < Cs ∧ 0 < Cd ∧ 0 < Cemb ∧ ∀ {T P p a R A r Csrc H Bc : ℝ},
    ∀ hT : 0 < T, 2 ≤ P → 0 < p → 0 ≤ a → |a| ≤ (3:ℝ)/2 → 1 ≤ R →
      0 ≤ A → 1 ≤ r → 0 ≤ Csrc → 0 ≤ H → 0 ≤ Bc →
    ∀ {n : ℕ}, 1 ≤ n → ∀ (b N o a₀ dHigh : ℕ)
      (v : SpaceTime → Space) (c : SpaceTime → ℝ) (normal : SpaceTime → Space)
      (V : ℕ → SoundProfile) (M G : SpaceTime → SoundState)
      (Bg U F : List Space → Trace T EnergySpace),
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let χ := conjugatingWeight a R
    let μ := densityMeasure (fun x => (χ x)^2)
    let ν : Measure ℝ := (ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p)
    let integrand := profileSoundFibre (meanProfileIntegrandWithin S n normal V)
    let W (j i : ℕ) (t : I) := profileSlabTimeWordJet transverseLabelAngleAxis 1 integrand j t i
    let z (y : SpaceTime) := energyPairMap (c y,v y)
    let u (y : SpaceTime) := χ y.2 • energyPairMap ((M y).snd,(M y).fst)
    let g (y : SpaceTime) := χ y.2 • energyPairMap ((G y).snd,(G y).fst)
    let J (l j : ℕ) (f : SpaceTime → AcousticFibre) (t : I) :=
      fun x => orderedWordJet axis (profileSlabTimeSlice T f j t) x l
    let src (w : List Space) := traceToLp hT.le (F w)
    let coeff := weightedProfileMeanCoefficient a R z
    let grow (m : ℕ) := P^(dHigh*(m+1)^2)*Real.exp ((dHigh:ℝ)*((m:ℝ)+1)^5)
    let B (m : ℕ) := manuscriptBackgroundSobolevNorm m Bg 0 0
    let d := b+2
    let A₀ := max A 33
    let A₁ := A₀+(1+A₀)
    let Fc := 3*Csrc*(r^o * Real.exp (Cd*(1+A₀)*(1+(o:ℝ))^16))
    let Vcap := 3*Csrc*(r^(o+2) * Real.exp (Cd*(1+A₀)*(1+((o+2:ℕ):ℝ))^16))
    let Dbase := max 1 Cemb*Real.sqrt T*((2:ℝ)^d*Fc+Bc*‖spatialSobolevTraceSize F d‖)
    let Dmix := max 1 Cs*Vcap
    let growthLoss := 9+(dHigh:ℝ)*(Real.log P*((d:ℝ)+1)^2+((d:ℝ)+1)^5)
    let timeFactor := (1+12*(6*(1+3*|a|)*H)*(N:ℝ))^N
    let D := ((Dbase+Dmix)*timeFactor)*(r^d*Real.exp (Cd*(1+A₁+growthLoss)*(1+(d:ℝ))^16))
    let Aout := A₁+(1+A₁+growthLoss)
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ M S → ContDiffOn ℝ ∞ G S →
    ContDiffOn ℝ ∞ normal S → (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V i) (S ×ˢ univ)) →
    EqOn G (fun z => -averageOf p (fun θ => profileKnownForce n (normal z) V (z,θ)+
      (inner ℝ (normal z) (V n (z,θ)).fst • (profileAngleDerivative (V 1) (z,θ)).fst,0))) O →
    (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) →
    (∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t)) →
    (∀ t : I, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x => u (t,x)) →
    (∀ t : I, (F [] t : Space → AcousticFibre) =ᵐ[volume] fun x => g (t,x)) →
    (∀ (t : I) x, profileSlabTimeSlice T u 1 t x = profileSlabTimeSlice T g 0 t x +
      ∑ j ∈ Finset.range (0+1), (0:ℕ).choose j • (profileSlabTimeSlice T (closedSoundSpatialOperator coeff) j t x)
        (profileSlabTimeSlice T u (0-j) t x,fderiv ℝ (profileSlabTimeSlice T u (0-j) t) x)) →
    weightedInverseBackgroundSobolevNorm d Bg 0 0 ≤ 2*P^a₀ →
    (∀ m, b ≤ m → angularFourierFactor*‖spatialSobolevTraceSize U m‖ ≤
      grow m*(angularFourierFactor*weightedInverseSourceSobolevNorm src m+
        B m*(angularFourierFactor*weightedInverseSourceSobolevNorm src b))) →
    (∀ m, d ≤ m → B m ≤ Bc*weight m A r) →
    (∀ (t : I) j, j < N → ∀ l x, ‖J l j z t x‖ ≤ H*weight (l+j) A r) →
    (∀ (t : I) j, j = 0 ∨ j < N → ∀ i,
      MemLp (W j i t) 2 (μ.prod ν) ∧ lpNorm (W j i t) 2 (μ.prod ν) ≤ Csrc*weight (i+j+o) A r) →
    0 ≤ D ∧ 0 ≤ Aout ∧ ∀ (t : I) j, j ≤ N → ∀ l,
      let F (x : Space) := orderedWordJet axis (fun y => soundFibreEquiv (profileSlabTimeSlice T M j t y)) x l
      let cap := D*weight (l+j) Aout r
      MemLp F 2 μ ∧ lpNorm F 2 μ ≤ cap ∧ ∀ x, χ x*‖F x‖ ≤ cap ∧ ‖F x‖ ≤ cap := by
  obtain ⟨Cs,Cd,hCs,hCd,hBudget⟩ := exists_closedMeanSource_conjugatedInverseBudgets_of_integrand
  obtain ⟨Cemb,hCemb,hMixed⟩ := exists_profileMean_mixedBounds_of_manuscriptInverse
  obtain ⟨Cd',hCd',hShift⟩ := lemma_3_4
  refine ⟨Cs,max Cd Cd',Cemb,hCs,hCd.trans_le (le_max_left _ _),hCemb,?_⟩
  intro T P p a R A r Csrc H Bc hT hP hp ha haabs hR hA hr hCsrc hH hBc n hn b N o a₀ dHigh v c normal V M G Bg U F
    I S O χ μ ν integrand W z u g J src coeff grow B d A₀ A₁ Fc Vcap Dbase Dmix growthLoss timeFactor D Aout
    hv hc hM hG hNormal hV hEq hU hF hURep hFRep hFirst hLow hHigh hBg hCoeff hW
  let K := max Cd Cd'
  have hK₀ : 0 ≤ K := (hCd.trans_le (le_max_left _ _)).le
  have hA₀ : 33 ≤ A₀ := le_max_right _ _
  have hA₁ : 2 ≤ A₁ := by dsimp only [A₁]; linarith only [hA₀]
  have hA₁₀ : 0 ≤ A₁ := zero_le_two.trans hA₁
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hLog : 0 ≤ Real.log P := Real.log_nonneg hP₁
  have hGrow (m : ℕ) : 1 ≤ grow m := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP₁)
    (Real.one_le_exp (by positivity))
  have hLoss : 0 ≤ growthLoss := by dsimp only [growthLoss]; positivity
  have hTc (x : ℕ) : 1 ≤ (2:ℝ)^x := one_le_pow₀ (by norm_num)
  have hFc : 0 ≤ Fc := by dsimp only [Fc]; positivity
  have hVc : 0 ≤ Vcap := by dsimp only [Vcap]; positivity
  have hDb : 0 ≤ Dbase := by
    dsimp only [Dbase]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Real.sqrt_nonneg _)) (by positivity)
  have hDm : 0 ≤ Dmix := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hVc
  have hOneT : 1 ≤ 1+12*(6*(1+3*|a|)*H)*(N:ℝ) := by
    exact le_add_of_nonneg_right (by positivity)
  have hTfac : 0 ≤ timeFactor := by dsimp only [timeFactor]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hAout : 0 ≤ Aout := by dsimp only [Aout]; positivity
  have hPromote (m : ℕ) : weight m A r ≤ weight m A₁ r := by
    have ha' : A ≤ A₁ := (le_max_left A 33).trans (by dsimp only [A₁]; linarith only [hA₀])
    unfold weight
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ha' (by positivity))) (by positivity)
  have hSrc : ∀ m, HasTimeL2SpatialWeakDerivativesTo m src := fun m =>
    (predecessor_traceToLp_spatialWord_bound hT.le F (hF m)).1
  have hReadSrc : ∀ᵐ t ∂timeMeasure T, (src [] t : Space → AcousticFibre) =ᵐ[volume] fun x => g (t,x) := by
    filter_upwards [traceToLp_ae hT.le (F []),ae_timeInterior T] with t ht htI
    have htI' : t ∈ I := Ioo_subset_Icc_self htI
    change src [] t = traceExtension hT.le (F []) t at ht
    rw [traceExtension,projIcc_of_mem hT.le htI'] at ht
    exact ht.symm ▸ hFRep ⟨t,htI'⟩
  let a' := a₀+2*(b+3)+1
  have hLow' : (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm d Bg 0 0 ≤ P^a' := by
    have h3 : (3:ℝ) ≤ P^2 := (by norm_num : (3:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ zero_le_two hP 2)
    have hNon : 0 ≤ weightedInverseBackgroundSobolevNorm d Bg 0 0 := by unfold weightedInverseBackgroundSobolevNorm; positivity
    calc
      _ ≤ (P^2)^(b+3)*(2*P^a₀) := mul_le_mul (pow_le_pow_left₀ (by norm_num) h3 _) hLow hNon (by positivity)
      _ ≤ (P^2)^(b+3)*(P*P^a₀) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP (by positivity)) (by positivity)
      _ = _ := by
        rw [show P*P^a₀ = P^(1+a₀) by rw [pow_add,pow_one],← pow_mul,← pow_add]
        congr 1
        dsimp only [a']
        omega
  refine ⟨hD,hAout,?_⟩
  intro t j hj l
  let s := l+j
  let k := s-1
  let Sc := max 1 ((Real.sqrt 3)^k*Cs)*Vcap
  let C₀ := max 1 ((Real.sqrt 3)^s*Cemb) *
    (grow (s+d)*Real.sqrt T*((2:ℝ)^(s+d)*Fc+Bc*‖spatialSobolevTraceSize F d‖))
  let C := 6*(1+3*|a|)*H
  let Ht := (Sc+C₀)*(1+12*C*(N:ℝ))^j
  have hSc : 0 ≤ Sc := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hVc
  have hC₀ : 0 ≤ C₀ := by
    dsimp only [C₀,grow]
    exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by positivity)
  have hHt : 0 ≤ Ht := by dsimp only [Ht,C]; positivity
  have hForce := hBudget hT hp haabs hR hA hr hCsrc hn normal V G (s+d) k N o
    hG hNormal hV hEq (fun t i _ => by simpa only [Nat.add_zero] using hW t 0 (Or.inl rfl) i)
    (fun t j hj i _ => hW t j (Or.inr hj) i)
  have hFcOld : 3*Csrc*(r^o * Real.exp (Cd*(1+A₀)*(1+(o:ℝ))^16)) ≤ Fc := by
    apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Cd Cd') (by positivity)) (by positivity)
  have hScOld : max 1 ((Real.sqrt 3)^k*Cs)*(3*Csrc*
      (r^(o+2)*Real.exp (Cd*(1+A₀)*(1+((o+2:ℕ):ℝ))^16))) ≤ Sc := by
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (le_max_left _ _))
    apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Cd Cd') (by positivity)) (by positivity)
  have hIn₀ (t : I) (m : ℕ) (hm : m ≤ s+d) :
      MemLp (J m 0 g t) 2 volume ∧ lpNorm (J m 0 g t) 2 volume ≤ Fc*weight m A₁ r := by
    have h := hForce.2.2.1 t m hm
    exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right hFcOld (by unfold weight; positivity))⟩
  have hIn (t : I) (j : ℕ) (hj : j < N) (m : ℕ) (hm : m+j+1 ≤ s) :
      MemLp (J m j g t) 2 volume ∧ lpNorm (J m j g t) 2 volume ≤ Sc*weight (m+j+1+d) A₁ r ∧
        ∀ x, ‖J m j g t x‖ ≤ Sc*weight (m+j+1+d) A₁ r := by
    have h := hForce.2.2.2 t j hj m (by dsimp only [k]; omega)
    have hle : _ ≤ Sc*weight (m+j+1+d) A₁ r := mul_le_mul hScOld
      (weight_mono_order hA₁₀ hr (by omega : m+j ≤ m+j+1+d)) (by unfold weight; positivity) hSc
    exact ⟨h.1,h.2.1.trans hle,fun x => (h.2.2 x).trans hle⟩
  have hMixed' := hMixed (a := a) hT hP hR hA₁ hr hH hFc hBc hSc b s N a' dHigh v c M G Bg 0 0 U F src
    hv hc hM hG hU hF hSrc hURep hFRep hReadSrc hFirst hLow' hHigh hIn₀
    (fun m hm _ => (hBg m hm).trans (mul_le_mul_of_nonneg_left (hPromote m) hBc))
    (fun t j hj m _ x => (hCoeff t j hj m x).trans (mul_le_mul_of_nonneg_left (hPromote (m+j)) hH)) hIn
  have hArrays := profileMean_physicalTimeArray_bounds_of_totalWeight (a := a) (R := R) hT ha
    (by simpa only [abs_of_nonneg ha] using haabs) hR hA₁₀ hr hHt M hM j l d t
    (fun m hm => hMixed' t j hj m (by dsimp only [s]; omega))
  have hScB : Sc ≤ Dmix*((2:ℝ)^(2*s)*grow (s+d)) := by
    dsimp only [Sc]
    have h := mul_le_mul_of_nonneg_right (sqrtThree_array_factor_le Cs s k (Nat.sub_le s 1)) hVc
    refine h.trans ?_
    rw [show (2:ℝ)^s*max 1 Cs*Vcap = Dmix*(2:ℝ)^s by dsimp only [Dmix]; ring]
    apply mul_le_mul_of_nonneg_left _ hDm
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : s ≤ 2*s)).trans
      (le_mul_of_one_le_right (by positivity) (hGrow _))
  have hC₀B : C₀ ≤ Dbase*((2:ℝ)^(2*s)*grow (s+d)) := by
    have hInner : (2:ℝ)^(s+d)*Fc+Bc*‖spatialSobolevTraceSize F d‖ ≤
        (2:ℝ)^s*((2:ℝ)^d*Fc+Bc*‖spatialSobolevTraceSize F d‖) := by
      rw [pow_add,mul_add]
      exact add_le_add (le_of_eq (mul_assoc _ _ _)) (le_mul_of_one_le_left (by positivity) (hTc _))
    dsimp only [C₀]
    calc
      _ ≤ ((2:ℝ)^s*max 1 Cemb)*(grow (s+d)*Real.sqrt T*
          ((2:ℝ)^s*((2:ℝ)^d*Fc+Bc*‖spatialSobolevTraceSize F d‖))) :=
        mul_le_mul (sqrtThree_array_factor_le Cemb s s le_rfl)
          (mul_le_mul_of_nonneg_left hInner (by dsimp only [grow]; positivity))
          (by dsimp only [grow]; positivity) (by positivity)
      _ = _ := by
        dsimp only [Dbase]
        rw [show 2*s = s+s by omega,pow_add]
        ring
  have hHtB : Ht ≤ (Dbase+Dmix)*timeFactor*((2:ℝ)^(2*s)*grow (s+d)) := by
    dsimp only [Ht]
    calc
      _ ≤ (Dmix*((2:ℝ)^(2*s)*grow (s+d))+Dbase*((2:ℝ)^(2*s)*grow (s+d)))*timeFactor :=
        mul_le_mul (add_le_add hScB hC₀B) (pow_le_pow_right₀ hOneT hj) (pow_nonneg (zero_le_one.trans hOneT) _)
          (by dsimp only [grow]; positivity)
      _ = _ := by ring
  have hShift' : Real.exp (growthLoss*((s:ℝ)+1)^15)*weight (s+d) A₁ r ≤
      (r^d*Real.exp (Cd'*(1+A₁+growthLoss)*(1+(d:ℝ))^16))*weight s Aout r := by
    simpa only [Aout,inv_one,one_pow,mul_one,one_mul] using
      (hShift s d A₁ growthLoss r 1 hA₁₀ hLoss hr zero_lt_one le_rfl).1
  have hArrayGrowth : (3:ℝ)^l*(2:ℝ)^(l+4*(l+1)^3)*(2:ℝ)^(2*s)*grow (s+d) ≤
      Real.exp (growthLoss*((s:ℝ)+1)^15) := by
    have hls : l ≤ s := by dsimp only [s]; omega
    simpa only [grow,growthLoss,Nat.cast_add,add_assoc] using meanInverse_arrayGrowth_le_exp hP dHigh d s l hls
  have hOut : (3:ℝ)^l*(2:ℝ)^(l+4*(l+1)^3)*(Ht*weight (l+j+d) A₁ r) ≤ D*weight s Aout r := by
    change (3:ℝ)^l*(2:ℝ)^(l+4*(l+1)^3)*(Ht*weight (s+d) A₁ r) ≤ _
    let Base := (Dbase+Dmix)*timeFactor
    have hBase : 0 ≤ Base := by dsimp only [Base]; positivity
    calc
      _ ≤ (3:ℝ)^l*(2:ℝ)^(l+4*(l+1)^3)*(Base*((2:ℝ)^(2*s)*grow (s+d))*weight (s+d) A₁ r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hHtB (by unfold weight; positivity)) (by positivity)
      _ = Base*((3:ℝ)^l*(2:ℝ)^(l+4*(l+1)^3)*(2:ℝ)^(2*s)*grow (s+d)*weight (s+d) A₁ r) := by ring
      _ ≤ Base*(Real.exp (growthLoss*((s:ℝ)+1)^15)*weight (s+d) A₁ r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          hArrayGrowth (by unfold weight; positivity)) hBase
      _ ≤ D*weight s Aout r := by
        change _ ≤ (Base*(r^d*Real.exp (K*(1+A₁+growthLoss)*(1+(d:ℝ))^16)))*weight s Aout r
        rw [mul_assoc Base]
        apply mul_le_mul_of_nonneg_left (hShift'.trans ?_) hBase
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right Cd Cd') (by positivity)) (by positivity)))
          (by positivity)) (by unfold weight; positivity)
  exact ⟨hArrays.1,hArrays.2.1.trans hOut,fun x => ⟨((hArrays.2.2 x).1).trans hOut,((hArrays.2.2 x).2).trans hOut⟩⟩

end ChaplyginBlowup.Acoustic
