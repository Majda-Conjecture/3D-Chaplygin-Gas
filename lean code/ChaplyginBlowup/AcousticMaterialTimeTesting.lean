import ChaplyginBlowup.AcousticMaterialSliceTesting
import ChaplyginBlowup.CompactPhysicalTestGraph
import ChaplyginBlowup.TimeInnerParts

/-! The distributional material splitting of the sound feedback gives
the time-space adjoint pairing for the same H¹ time graph. -/

noncomputable section

open Set MeasureTheory Filter TemperedDistribution
open scoped ContDiff SchwartzMap LineDeriv RealInnerProductSpace

namespace ChaplyginBlowup.Sobolev

open TimeSobolev Acoustic

local notation "Dist" => 𝓢'(Space,ℂ)
local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2
local notation "L²" => SpatialL2

set_option maxHeartbeats 6700000 in
theorem materialTime_l2_adjointPairing {T : ℝ} (hT : 0 < T)
    (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t j, boundedSobolevCoefficient 1 (v t j))
    (U : H1 (E := L²) T) (Q : TimeL2 T L²) (V₀ V₁ : Fin 3 → TimeL2 T L²)
    (hV₀ : ∀ j, ∀ᵐ t ∂timeMeasure T,
      V₀ j t = scalarCoefficientL2 (hv t j [] (by decide)).2 ((U : Graph T L²).fst t))
    (hV₁ : ∀ j, ∀ᵐ t ∂timeMeasure T,
      V₁ j t = scalarCoefficientL2 (hv t j [j] (by simp)).2 ((U : Graph T L²).fst t))
    (hQ : ∀ᵐ t ∂timeMeasure T,
      D (Q t) = D ((U : Graph T L²).snd t) + advectionDist (v t) (D ((U : Graph T L²).fst t)))
    (W : H1 (E := L²) T) (hW₀ : trace hT W (leftEndpoint hT.le) = 0)
    (hWT : trace hT W (rightEndpoint hT.le) = 0)
    (φ : ℝ → 𝓢(Space,ℂ)) (V : Fin 3 → TimeL2 T L²)
    (hVal : ∀ᵐ t ∂timeMeasure T, (W : Graph T L²).fst t = (φ t).toLp 2 volume)
    (hDer : ∀ j, ∀ᵐ t ∂timeMeasure T, V j t = (∂_{axis j} (φ t)).toLp 2 volume) :
    ⟪Q,(W : Graph T L²).fst⟫+
      (∑ j : Fin 3, (⟪V₀ j,V j⟫+⟪V₁ j,(W : Graph T L²).fst⟫)) +
        ⟪(U : Graph T L²).fst,(W : Graph T L²).snd⟫ = 0 := by
  let τ := timeMeasure T
  let u := (U : Graph T L²)
  let w := (W : Graph T L²)
  have hSlice : ∀ᵐ t ∂τ, ⟪Q t,w.fst t⟫+
        (∑ j : Fin 3, (⟪V₀ j t,V j t⟫ + ⟪V₁ j t,w.fst t⟫)) =
        ⟪u.snd t,w.fst t⟫ := by
    filter_upwards [hQ,hVal,ae_all_iff.mpr hDer,ae_all_iff.mpr hV₀,ae_all_iff.mpr hV₁]
      with t hqt hwt hD hA hB
    simp only [w,hwt,hD,hA,hB]
    exact materialDist_l2_innerTest (v t) (hv t) (u.fst t) (u.snd t) (Q t) hqt (φ t)
  have hL (j : Fin 3) : Integrable (fun t => ⟪V₀ j t,V j t⟫) τ :=
    L2.integrable_inner (V₀ j) (V j)
  have hR (j : Fin 3) : Integrable (fun t => ⟪V₁ j t,w.fst t⟫) τ :=
    L2.integrable_inner (V₁ j) w.fst
  have hInt (j : Fin 3) : Integrable (fun t => ⟪V₀ j t,V j t⟫+⟪V₁ j t,w.fst t⟫) τ :=
    (hL j).add (hR j)
  have hInner (F G : TimeL2 T L²) : (∫ t, ⟪F t,G t⟫ ∂τ) = ⟪F,G⟫ :=
    (L2.inner_def (𝕜 := ℝ) F G).symm
  have hS := integral_congr_ae hSlice
  rw [integral_add (L2.integrable_inner Q w.fst)
    (integrable_finsetSum Finset.univ fun j _ => hInt j),
    integral_finsetSum Finset.univ (fun j _ => hInt j),hInner Q w.fst,hInner u.snd w.fst] at hS
  have hTerms :
      (∑ j : Fin 3, ∫ t, ⟪V₀ j t,V j t⟫+⟪V₁ j t,w.fst t⟫ ∂τ) =
        ∑ j : Fin 3, (⟪V₀ j,V j⟫+⟪V₁ j,w.fst⟫) := by
    exact Finset.sum_congr rfl fun j _ => by
      rw [integral_add (hL j) (hR j),hInner,hInner]
  rw [hTerms] at hS
  have hP : ⟪u.snd,w.fst⟫+⟪u.fst,w.snd⟫ = 0 := by
    simpa only [u,w,hW₀,hWT,inner_zero_right,sub_self] using H1_inner_time_parts hT U W
  change ⟪Q,w.fst⟫+
      (∑ j : Fin 3, (⟪V₀ j,V j⟫+⟪V₁ j,w.fst⟫)) + ⟪u.fst,w.snd⟫ = 0
  simpa only [hS] using hP


set_option maxHeartbeats 7900000 in
theorem exists_materialCompactTestingPaths {T : ℝ} (hT : 0 < T)
    {ψ : SpaceTime → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hK : HasCompactSupport ψ)
    (hS : tsupport ψ ⊆ Prod.fst ⁻¹' Ioo 0 T) :
    ∃ (W : H1 (E := L²) T) (V : Fin 3 → TimeL2 T L²) (φ : ℝ → 𝓢(Space,ℂ)),
      trace hT W (leftEndpoint hT.le) = 0 ∧ trace hT W (rightEndpoint hT.le) = 0 ∧
      (∀ᵐ t ∂timeMeasure T, (W : Graph T L²).fst t = (φ t).toLp 2 volume) ∧
      (∀ j, ∀ᵐ t ∂timeMeasure T, V j t = (∂_{axis j} (φ t)).toLp 2 volume) ∧
      (∀ᵐ t ∂timeMeasure T, (fun x => ψ (t,x)) =ᵐ[volume] (W : Graph T L²).fst t) ∧
      (∀ᵐ t ∂timeMeasure T, (fun x => directional (1,0) ψ (t,x)) =ᵐ[volume] (W : Graph T L²).snd t) ∧
      (∀ j, ∀ᵐ t ∂timeMeasure T, (fun x => directional (0,axis j) ψ (t,x)) =ᵐ[volume] V j t) := by
  have hGraph := exists_compactPhysicalTestGraph hT hψ hK hS
  rcases hGraph with ⟨W,hW₀,hWT,hVal,hDer⟩
  have hPath := exists_physicalTestPath hψ hK
  rcases hPath with ⟨_,_,dPath,_,_,_,hdPath,hRep⟩
  let V (j : Fin 3) := continuousTimeL2 (T := T) (hdPath j).continuousOn
  let K := Prod.snd '' tsupport ψ
  have hC : IsCompact K := hK.isCompact.image continuous_snd
  have hReg (t : ℝ) : ContDiff ℝ ∞ (fun x : Space => ψ (t,x)) :=
    hψ.comp (contDiff_const.prodMk contDiff_id)
  have hSupp (t : ℝ) : HasCompactSupport (fun x : Space => ψ (t,x)) := by
    apply hC.of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun x hx => ⟨(t,x),subset_tsupport _ hx,rfl⟩) hC.isClosed
  let φ (t : ℝ) := (hSupp t).toSchwartzMap (hReg t)
  have hSp (t : ℝ) (j : Fin 3) (x : Space) :
      (∂_{axis j} (φ t)) x = directional (0,axis j) ψ (t,x) := by
    have hd := (hψ.differentiable (by simp) (t,x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ (ψ ∘ Prod.mk t) x (axis j) = _
    rw [hd.fderiv]
    rfl
  have hDV (j : Fin 3) : ∀ᵐ t ∂timeMeasure T,
      (fun x => directional (0,axis j) ψ (t,x)) =ᵐ[volume] V j t := by
    filter_upwards [continuousTimeL2_ae (T := T) (hdPath j).continuousOn] with t ht
    rw [show V j t = dPath t j from ht]
    exact ((hRep t).2.2 j).symm
  refine ⟨W,V,φ,hW₀,hWT,?_,?_,hVal,hDer,hDV⟩
  · filter_upwards [hVal] with t ht
    apply Lp.ext
    exact ht.symm.trans ((φ t).coeFn_toLp 2 volume).symm
  · intro j
    filter_upwards [hDV j] with t ht
    apply Lp.ext
    filter_upwards [ht, (∂_{axis j} (φ t)).coeFn_toLp 2 volume] with x hx hy
    rw [← hx,hy,hSp]

end ChaplyginBlowup.Sobolev
