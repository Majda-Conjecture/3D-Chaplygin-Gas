import ChaplyginBlowup.AcousticWeightedExogenousJets
import ChaplyginBlowup.AcousticProjectedForceRegularity
import ChaplyginBlowup.AcousticPressureSpatialJets

/-! After advancing the symmetric solution by one spatial order,
recover the differentiated pressure of the same solution. The raw
force is the local feedback plus the exogenous term. The projection
uses the original physical density on every time slice. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Variational

/-- Actual pressure and raw forcing derivatives for one fixed density
projection. The base fields are the original physical pressure and
the raw source of that same solution. -/
structure AcousticPressureSpatialData (T : ℝ) (n : ℕ) (κ : ℝ)
    (ρ : ℝ → Space → ℝ) (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
    (hA : ∀ l : List Space, MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T))
    (S : Variables ℝ) (F : spaceFirstL2 T) where
  potential : List Space → Variables ℝ
  raw : List Space → spaceFirstL2 T
  gradient : List Space → spaceFirstL2 T
  potential_base : potential [] = S
  raw_base : raw [] = F
  raw_spatial : HasSpatialWeakDerivativesTo n raw
  gradient_spatial : HasSpatialWeakDerivativesTo n gradient
  sobolev : ∀ l : List Space, l.length ≤ n → (potential l).Sobolev (timeMeasure T)
  gradient_integrable : ∀ l, MemLp (potential l).q 2 ((timeMeasure T).prod (volume : Measure Space))
  gradient_represents : ∀ l, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
    (slabSpatialSlices T).symm (gradient l) t x = (potential l).q (t,x)
  potential_spatial : ∀ l e, l.length < n →
    IsSlabWeakSpatialDerivative (Ioo 0 T) e (potential l).potential (potential (e::l)).potential
  density_equation : ∀ l : List Space, l.length ≤ n →
    let L := (slabSpatialSlices T).symm
    let B (j : List Space) := spaceFirstSlabMultiplier (hA j)
    let C := B [] (raw l)+spatialWeakCommutator B (fun j => raw j-gradient j) l
    κ*‖gradient l‖ ≤ ‖C‖ ∧
    ∀ᵐ t ∂timeMeasure T,
      let G := gradientSpace (volume : Measure Space)
      let M := spatialCoefficientL2 (densityOperator_memLp (hρ t))
      G.starProjection (M (L (gradient l) t)) = G.starProjection (L C t)

set_option maxHeartbeats 17500000 in
theorem exists_pressureSpatialJets_of_symmetricTrace {T κ : ℝ} (hT : 0 < T)
    (n : ℕ) (hκ : 0 < κ)
    (ρ : ℝ → Space → ℝ) (hρ₀ : ∀ t, 0 < ρ t 0)
    (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
    (hPos : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), κ ≤ ρ t x)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (ρ t) x| ≤ 1/2)
    (hPath : ContinuousOn (fun t => densityCoefficient (ρ t) (hρ t).1.aemeasurable (hSmall t))
      (Icc 0 T))
    (Q : ℝ → Space → AcousticFibre →L[ℝ] AcousticFibre)
    (hQ : ∀ t, MemLp (Q t) ∞ (volume : Measure Space))
    (W : List Space → Trace T EnergySpace)
    (hW : ∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t))
    (X : List Space → TimeL2 T EnergySpace) (hX : HasTimeL2SpatialWeakDerivativesTo n X)
    (G : TimeL2 T EnergySpace) (S : Variables ℝ)
    (hS : S.Sobolev (timeMeasure T)) (hL2 : MemLp S.q 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hForce : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (G t x).snd = S.q (t,x)) :
    let I := Icc (0:ℝ) T
    let K (t : ℝ) := spatialCoefficientL2 (hQ t)
    let A (t : ℝ) := massProjectedAcousticForce (densityCoefficient (ρ t) (hρ t).1.aemeasurable (hSmall t))
    let hA := massProjectedAcousticForce_continuous.comp_continuousOn hPath
    let R (t : ℝ) := (A t).comp (K t)
    let C (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ z.1)) z.2
    ∀ (hK : ContinuousOn K I) (hQs : ∀ t : I, ContDiff ℝ ∞ (Q t)),
    let hR := hA.clm_comp hK
    ∀ (b : List Space → ℝ) (L : List Space → ℝ≥0),
    (∀ (t : I) l x, ‖orderedDerivative l (Q t) x‖ ≤ b l) →
    (∀ l (t s : I) x, ‖orderedDerivative l (Q t) x-orderedDerivative l (Q s) x‖ ≤ L l*dist t s) →
    G = boundedL2Multiplier (memLp_top_of_timeContinuousOn hA) (X [])+
      boundedL2Multiplier (memLp_top_of_timeContinuousOn hR) (traceToLp hT.le (W [])) →
    ∀ hC : ∀ l, MemLp (C l) ∞ (labelSlabMeasure T),
    (∀ l, StronglyMeasurable (C l)) →
    (∀ l, ∃ M : ℝ≥0, ∀ᵐ t ∂timeMeasure T, LipschitzWith M (fun x : Space => C l (t,x))) →
    let U := traceToLp hT.le (W [])
    let F := X []+boundedL2Multiplier (memLp_top_of_timeContinuousOn hK) U
    ∃ J : List Space → TimeL2 T EnergySpace,
      J [] = G ∧ HasTimeL2SpatialWeakDerivativesTo n J ∧
      Nonempty (AcousticPressureSpatialData T n κ ρ hρ hC S
        (slabSpatialSlices T (acousticVectorL2.compLpL 2 (timeMeasure T) F))) := by
  intro I K A hA R C hK hQs hR b L hb hL hEq hC hCm hCl U₀ F₀
  let τ := timeMeasure T
  let U (j : List Space) := traceToLp hT.le (W j)
  have hU : HasTimeL2SpatialWeakDerivativesTo n U := by
    intro l e hl
    filter_upwards [traceToLp_ae hT.le (W l),traceToLp_ae hT.le (W (e::l))] with t h₁ h₂
    change U l t = W l (projIcc 0 T hT.le t) at h₁
    change U (e::l) t = W (e::l) (projIcc 0 T hT.le t) at h₂
    rw [h₁,h₂]
    exact hW _ l e hl
  have hProduct := exists_timeL2_spatialJets_of_localMultiplier (E := AcousticFibre) hT.le n
    (fun t : I => Q t) hQs b L hb hL U hU
  rcases hProduct with ⟨D,hD,_,hDRep⟩
  let hKmem := memLp_top_of_timeContinuousOn hK
  let KA := boundedL2Multiplier hKmem
  let MA := boundedL2Multiplier (memLp_top_of_timeContinuousOn hA)
  let RA := boundedL2Multiplier (memLp_top_of_timeContinuousOn hR)
  have hD₀ : D [] = KA (U []) := by
    apply Lp.ext
    have hTime : ∀ᵐ t ∂τ, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hDRep,boundedL2Multiplier_ae hKmem (U []),hTime] with t ht hk hi
    have htI : t ∈ I := Ioc_subset_Icc_self hi
    rw [projIcc_of_mem hT.le htI] at ht
    change KA (U []) t = K t (U [] t) at hk
    rw [hk]
    apply Lp.ext
    change ∀ᵐ x ∂(volume : Measure Space), D [] t x = Q t x (U [] t x) at ht
    filter_upwards [ht,spatialCoefficientL2_ae (hQ t) (U [] t)] with x hx hy
    exact hx.trans hy.symm
  have hComp : MA (KA (U [])) = RA (U []) := by
    apply Lp.ext
    filter_upwards [boundedL2Multiplier_ae (memLp_top_of_timeContinuousOn hA) (KA (U [])),
      boundedL2Multiplier_ae hKmem (U []),
      boundedL2Multiplier_ae (memLp_top_of_timeContinuousOn hR) (U [])] with t h₁ h₂ h₃
    change MA (KA (U [])) t = A t (KA (U []) t) at h₁
    change KA (U []) t = K t (U [] t) at h₂
    change RA (U []) t = R t (U [] t) at h₃
    rw [h₁,h₂,h₃] <;> rfl
  have hJet := exists_massProjectedAcousticForce_spatialJets n hκ ρ hρ₀ hρ hPos hSmall hPath
    (X+D) (hX.add hD) hC hCm hCl
  rcases hJet with ⟨J,hJ₀,hJ,hDensityEq⟩
  have hJG : J [] = G := by
    rw [show G = MA (X [])+RA (U []) from hEq]
    change J [] = MA (X []+D []) at hJ₀
    rw [hJ₀,map_add,hD₀,hComp]
  let B (l : List Space) := acousticVectorL2.compLpL 2 τ (J l)
  have hVector (e : Space) {u w : EnergySpace} (h : IsSpatialWeakDerivative e u w) :
      IsSpatialWeakDerivative e (acousticVectorL2 u) (acousticVectorL2 w) :=
    IsSpatialWeakDerivative.compLpL (E := AcousticFibre) (F := Space) h (WithLp.sndL 2 ℝ ℝ Space)
  have hB : HasTimeL2SpatialWeakDerivativesTo n B :=
    hJ.map acousticVectorL2 hVector
  have hBase : ∀ᵐ t ∂τ, (B [] t : Space → Space) =ᵐ[volume] (fun x => S.q (t,x)) := by
    filter_upwards [hForce,acousticVectorL2.coeFn_compLpL (J [])] with t ht hu
    change B [] t = acousticVectorL2 (J [] t) at hu
    rw [hu,hJG]
    exact (acousticVectorL2_ae (G t)).trans ht
  have hV := exists_pressurePotential_spatialJets n S hS hL2 B hB hBase
  rcases hV with ⟨V,hV₀,hVS,hVB,hVRep,hVd⟩
  let Q (l : List Space) := acousticVectorL2.compLpL 2 τ ((X+D) l)
  let e := slabSpatialSlices T
  have hQ' : HasTimeL2SpatialWeakDerivativesTo n Q :=
    (hX.add hD).map acousticVectorL2 hVector
  refine ⟨J,hJG,hJ,⟨{
    potential := V
    raw := fun l => e (Q l)
    gradient := fun l => e (B l)
    potential_base := hV₀
    raw_base := ?_
    raw_spatial := fun l a hl => isSpatialWeakDerivative_slabSpatialSlices (hQ' l a hl)
    gradient_spatial := fun l a hl => isSpatialWeakDerivative_slabSpatialSlices (hB l a hl)
    sobolev := hVS
    gradient_integrable := hVB
    gradient_represents := ?_
    potential_spatial := hVd
    density_equation := hDensityEq
  }⟩⟩
  · change e (acousticVectorL2.compLpL 2 τ (X []+D [])) =
      e (acousticVectorL2.compLpL 2 τ (X []+KA (U [])))
    rw [hD₀]
  · intro l
    simp only [e,LinearIsometryEquiv.symm_apply_apply]
    exact hVRep l

end ChaplyginBlowup.Acoustic
