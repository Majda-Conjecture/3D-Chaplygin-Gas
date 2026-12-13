import ChaplyginBlowup.FourierInputSpatialJets
import ChaplyginBlowup.AcousticEnergyProjection

/-! The original weighted mass and vector forces are combined into the
actual symmetric forcing, with all finite weak coordinate derivatives
controlled by their Fourier Sobolev norms. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 12000000 in
theorem exists_externalAcousticForce_spatialJets {T : ℝ} (m : ℕ)
    (f : SpaceTime → ℝ) (F : SpaceTime → Space)
    (u g : TimeL2 T Sobolev.SpatialL2) (v k : Fin 3 → TimeL2 T Sobolev.SpatialL2)
    (hu : ∀ᵐ t ∂timeMeasure T, Sobolev.IsWeightedTransform m (u t) (g t))
    (hv : ∀ i, ∀ᵐ t ∂timeMeasure T, Sobolev.IsWeightedTransform m (v i t) (k i t))
    (hf : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), u t x = (f (t,x):ℂ))
    (hF : ∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      v i t x = ((F (t,x) i : ℝ):ℂ)) :
    let P := energyPairMap.comp (inl ℝ ℝ Space)
    let Q (i : Fin 3) := (energyPairMap.comp (inr ℝ ℝ Space)).comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis i))
    ∃ J : List Space → TimeL2 T EnergySpace, HasTimeL2SpatialWeakDerivativesTo m J ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), J [] t x = energyPairMap (f (t,x),F (t,x))) ∧
      ∀ I : List (Fin 3), ‖J (I.map axis)‖ ≤ ‖P‖*‖g‖+∑ i : Fin 3, ‖Q i‖*‖k i‖ := by
  intro P Q
  let τ := timeMeasure T
  let μ := (volume : Measure Space)
  obtain ⟨U,hUrep,hU,hUbd⟩ := Sobolev.exists_real_timeL2_weakSpatialJets_of_weightedTransform m u g f hu hf
  choose V hVrep hV hVbd using fun i : Fin 3 =>
    Sobolev.exists_real_timeL2_weakSpatialJets_of_weightedTransform m (v i) (k i)
      (fun z => F z i) (hv i) (hF i)
  let p := P.compLpL 2 μ
  let q (i : Fin 3) := (Q i).compLpL 2 μ
  let U' (l : List Space) := p.compLpL 2 τ (U l)
  let V' (i : Fin 3) (l : List Space) := (q i).compLpL 2 τ (V i l)
  let J (l : List Space) := U' l+∑ i : Fin 3,V' i l
  have hU' : HasTimeL2SpatialWeakDerivativesTo m U' :=
    hU.map p (fun _ _ _ h => h.compLpL P)
  have hV' (i : Fin 3) : HasTimeL2SpatialWeakDerivativesTo m (V' i) :=
    (hV i).map (q i) (fun _ _ _ h => h.compLpL (Q i))
  refine ⟨J,hU'.add (HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ V'
    (fun i _ => hV' i)),?_,?_⟩
  · have hB (i : Fin 3) : ∀ᵐ t ∂τ, V' i [] t = q i (V i [] t) :=
      (q i).coeFn_compLpL (V i [])
    have hA : ∀ᵐ t ∂τ, U' [] t = p (U [] t) := p.coeFn_compLpL (U [])
    filter_upwards [hUrep,ae_all_iff.mpr hVrep,hA,ae_all_iff.mpr hB,
      Lp.coeFn_add (U' []) (∑ i : Fin 3,V' i []),
      Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 3 => V' i [])] with t huₜ hvₜ ha hb hAdd hSum
    have he : J [] t = p (U [] t)+∑ i : Fin 3,q i (V i [] t) := by
      change J [] t = _
      rw [show J [] t = U' [] t+(∑ i : Fin 3,V' i []) t from hAdd,ha,
        show (∑ i : Fin 3,V' i []) t = ∑ i : Fin 3,V' i [] t from hSum]
      simp only [hb]
    rw [he]
    filter_upwards [huₜ,ae_all_iff.mpr hvₜ,P.coeFn_compLpL (U [] t),
      ae_all_iff.mpr (fun i => (Q i).coeFn_compLpL (V i [] t)),
      Lp.coeFn_add (p (U [] t)) (∑ i : Fin 3,q i (V i [] t)),
      Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 3 => q i (V i [] t))]
      with x hx hy hp hq hAdd' hSum'
    rw [show (p (U [] t)+∑ i : Fin 3,q i (V i [] t)) x =
      p (U [] t) x+(∑ i : Fin 3,q i (V i [] t)) x from hAdd',
      show (∑ i : Fin 3,q i (V i [] t)) x = ∑ i : Fin 3,q i (V i [] t) x from hSum']
    have hp' : p (U [] t) x = P (f (t,x)) := hp.trans (congrArg P hx)
    have hq' (i : Fin 3) : q i (V i [] t) x = Q i (F (t,x) i) :=
      (hq i).trans (congrArg (Q i) (hy i))
    rw [hp']
    simp only [hq']
    change energyPairMap (f (t,x),0)+∑ i : Fin 3, energyPairMap (0,F (t,x) i • axis i) =
      energyPairMap (f (t,x),F (t,x))
    rw [← map_sum,← map_add]
    apply congrArg energyPairMap
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simpa only [Prod.snd_add,Prod.snd_sum,zero_add,axis,EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (F (t,x))
  · intro I
    let l := I.map axis
    have hP : ‖p.compLpL 2 τ‖ ≤ ‖P‖ :=
      (p.norm_compLpL_le (p := 2) (μ := τ)).trans (P.norm_compLpL_le (p := 2) (μ := μ))
    have hQ (i : Fin 3) : ‖(q i).compLpL 2 τ‖ ≤ ‖Q i‖ :=
      ((q i).norm_compLpL_le (p := 2) (μ := τ)).trans ((Q i).norm_compLpL_le (p := 2) (μ := μ))
    have h₁ : ‖U' l‖ ≤ ‖P‖*‖g‖ :=
      ((p.compLpL 2 τ).le_of_opNorm_le hP (U l)).trans (mul_le_mul_of_nonneg_left (hUbd I) (norm_nonneg _))
    have h₂ (i : Fin 3) : ‖V' i l‖ ≤ ‖Q i‖*‖k i‖ :=
      (((q i).compLpL 2 τ).le_of_opNorm_le (hQ i) (V i l)).trans
        (mul_le_mul_of_nonneg_left (hVbd i I) (norm_nonneg _))
    exact (norm_add_le _ _).trans (add_le_add h₁
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h₂ i)))

end ChaplyginBlowup.Acoustic
