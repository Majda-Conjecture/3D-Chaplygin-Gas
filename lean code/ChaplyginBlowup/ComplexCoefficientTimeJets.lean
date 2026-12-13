import ChaplyginBlowup.TimeL2OrderedSpatialProduct
import ChaplyginBlowup.ComplexSlabCoefficient
import ChaplyginBlowup.OrderedSpatialCoefficient
import ChaplyginBlowup.AcousticBesselRemainderL2

/-! The actual complex coefficient multipliers already used for the
regular Jacobi source preserve the ordered time-slice derivatives.
Their spatial product is the one in the weak Bessel identity. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace Distributions

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

set_option maxHeartbeats 15500000 in
theorem exists_complexCoefficient_timeJets {T : ℝ} (N : ℕ)
    (a : ℝ → Space → ℂ) (ha : ∀ t, ContDiff ℝ ∞ (a t))
    (b : List Space → ℝ)
    (hb : ∀ t l x, ‖orderedDerivative l (a t) x‖ ≤ b l)
    (hma : ∀ l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (a z.1) z.2)
      ((timeMeasure T).prod (volume : Measure Space)))
    (U : List Space → TimeL2 T SpatialL2)
    (hU : ∀ l e, l.length < N → ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (U l t) (U (e::l) t)) :
    let hm (t : ℝ) (l : List Space) : MemLp (orderedDerivative l (a t)) ⊤ (volume : Measure Space) :=
      memLp_top_of_bound
        (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (ha t).contDiffOn)).continuous.aestronglyMeasurable
        (b l) (Eventually.of_forall (hb t l))
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ l, ∀ᵐ t ∂timeMeasure T, V l t = ((derivativePartitions l).map
        (fun p => scalarCoefficientL2 (hm t p.1) (U p.2 t))).sum) ∧
      (∀ᵐ t ∂timeMeasure T, V [] t = scalarCoefficientL2 (hm t []) (U [] t)) ∧
      ∀ l e,l.length < N → ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (V l t) (V (e::l) t) := by
  intro hm
  let P := ContinuousLinearMap.mul ℝ ℂ
  let A (t : ℝ) := P ∘ a t
  have hA (t : ℝ) : ContDiff ℝ ∞ (A t) := P.contDiff.comp (ha t)
  have hWord (t : ℝ) (l : List Space) (x : Space) :
      orderedDerivative l (A t) x = P (orderedDerivative l (a t) x) :=
    orderedDerivative_map isOpen_univ l P (ha t).contDiffOn (mem_univ x)
  have hAb (t : ℝ) (l : List Space) (x : Space) : ‖orderedDerivative l (A t) x‖ ≤ b l := by
    rw [hWord]
    exact (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _).trans (hb t l x)
  let L (t : ℝ) := spatialOrderedMultiplier (hA t) b (hAb t)
  have hL (t : ℝ) (l : List Space) (u : SpatialL2) :
      L t l u = scalarCoefficientL2 (hm t l) u := by
    apply Lp.ext
    filter_upwards [spatialCoefficientL2_ae _ u,scalarCoefficientL2_ae (hm t l) u] with x hx h'
    change L t l u x = orderedDerivative l (A t) x (u x) at hx
    rw [hx,h',hWord] <;> rfl
  choose M _ hM using fun l =>
    exists_complexSlabMultiplier ((norm_nonneg _).trans (hb 0 l 0))
      (fun z : SpaceTime => orderedDerivative l (a z.1) z.2) (hma l)
      (Eventually.of_forall fun z => hb z.1 l z.2) (fun t => hm t l)
  have hM' (l : List Space) (u : TimeL2 T SpatialL2) :
      ∀ᵐ t ∂timeMeasure T, M l u t = L t l (u t) := (hM l u).mono fun t ht =>
    ht.trans (hL t l (u t)).symm
  have hD (t : ℝ) (_ : t ∈ Icc 0 T) (l : List Space) (e : Space) {u v : SpatialL2}
      (hw : IsSpatialWeakDerivative e u v) :
      IsSpatialWeakDerivative e (L t l u) (L t (e::l) u+L t l v) := by
    rw [add_comm]
    exact hw.spatialOrderedMultiplier (hA t) b (hAb t) l
  obtain ⟨V,_,hV,hV'⟩ := exists_timeL2_orderedSpatialProduct N L M hM' hD U hU
  have hRep (l : List Space) : ∀ᵐ t ∂timeMeasure T, V l t = ((derivativePartitions l).map
      (fun p => scalarCoefficientL2 (hm t p.1) (U p.2 t))).sum := by
    filter_upwards [hV l] with t ht
    simpa only [orderedJetProduct,hL] using ht
  exact ⟨V,hRep,(hRep []).mono fun t ht => by simpa only [derivativePartitions,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,add_zero] using ht,hV'⟩

set_option maxHeartbeats 15500000 in
/-- The subtraction and finite sum in the physical mass and flux
remainders preserve the same time-slice derivatives. -/
theorem exists_complexCoefficient_timeJets_sub_sum {T : ℝ} {ι : Type*} [Fintype ι] (N : ℕ)
    (a : ι → ℝ → Space → ℂ) (ha : ∀ i t, ContDiff ℝ ∞ (a i t))
    (b : ι → List Space → ℝ)
    (hb : ∀ i t l x, ‖orderedDerivative l (a i t) x‖ ≤ b i l)
    (hma : ∀ i l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (a i z.1) z.2)
      ((timeMeasure T).prod (volume : Measure Space)))
    (U : ι → List Space → TimeL2 T SpatialL2) (F : List Space → TimeL2 T SpatialL2)
    (hU : ∀ i l e, l.length < N →
      ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (U i l t) (U i (e::l) t))
    (hF : ∀ l e, l.length < N →
      ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (F l t) (F (e::l) t)) :
    let hm (i : ι) (t : ℝ) : MemLp (a i t) ⊤ (volume : Measure Space) :=
      memLp_top_of_bound (ha i t).continuous.aestronglyMeasurable (b i [])
        (Eventually.of_forall (hb i t []))
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, V [] t = F [] t-∑ i,scalarCoefficientL2 (hm i t) (U i [] t)) ∧
      ∀ l e,l.length < N →
        ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (V l t) (V (e::l) t) := by
  intro hm
  choose R _ hR hRD using fun i =>
    exists_complexCoefficient_timeJets N (a i) (ha i) (b i) (hb i) (hma i) (U i) (hU i)
  let V (l : List Space) := F l-∑ i,R i l
  have hSlice (l : List Space) : ∀ᵐ t ∂timeMeasure T, V l t = F l t-∑ i,R i l t := by
    filter_upwards [Lp.coeFn_sub (F l) (∑ i,R i l),
      Lp.coeFn_fun_finsetSum Finset.univ (fun i => R i l)] with t h₁ h₂
    rw [show V l t = F l t-(∑ i,R i l) t from h₁,show (∑ i,R i l) t = ∑ i,R i l t from h₂]
  refine ⟨V,?_,?_⟩
  · filter_upwards [hSlice [],ae_all_iff.mpr hR] with t h₁ h₂
    rw [h₁]
    exact congrArg (fun z => F [] t-z) (Finset.sum_congr rfl (fun i _ => h₂ i))
  · exact HasTimeL2SpatialWeakDerivativesTo.sub (U := F) hF
      (HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ R (fun i _ => hRD i))

set_option maxHeartbeats 14500000 in
/-- The construction gives derivatives of the already chosen remainder,
identified by its distributional formula on the same time slices. -/
theorem exists_timeJets_of_materialRemainder {T : ℝ} {ι : Type*} [Fintype ι] (N : ℕ)
    (a : ι → ℝ → Space → ℂ) (ha : ∀ i t, ContDiff ℝ ∞ (a i t))
    (hTemperate : ∀ i t, (a i t).HasTemperateGrowth)
    (b : ι → List Space → ℝ)
    (hb : ∀ i t l x, ‖orderedDerivative l (a i t) x‖ ≤ b i l)
    (hma : ∀ i l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (a i z.1) z.2)
      ((timeMeasure T).prod (volume : Measure Space)))
    (U : ι → List Space → TimeL2 T SpatialL2) (F : List Space → TimeL2 T SpatialL2)
    (hU : ∀ i l e, l.length < N →
      ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (U i l t) (U i (e::l) t))
    (hF : ∀ l e, l.length < N →
      ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (F l t) (F (e::l) t))
    (R : TimeL2 T SpatialL2) :
    let D := Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2
    (∀ᵐ t ∂timeMeasure T, D (R t) = D (F [] t)-
      ∑ i,TemperedDistribution.smulLeftCLM ℂ (a i t) (D (U i [] t))) →
    ∃ V : List Space → TimeL2 T SpatialL2, V [] = R ∧
      ∀ l e,l.length < N →
        ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (V l t) (V (e::l) t) := by
  intro D hR
  obtain ⟨V,hV,hVD⟩ := exists_complexCoefficient_timeJets_sub_sum N a ha b hb hma U F hU hF
  refine ⟨V,?_,hVD⟩
  apply Lp.ext
  filter_upwards [hV,hR] with t hv hr
  have hinj : Function.Injective D :=
    LinearMap.ker_eq_bot.mp (show D.ker = ⊥ from Lp.ker_toTemperedDistributionCLM_eq_bot)
  apply hinj
  rw [hv,map_sub,map_sum,hr]
  congr 1
  exact Finset.sum_congr rfl fun i _ => scalarCoefficientL2_toDist (hTemperate i t) _ _

end ChaplyginBlowup.Sobolev
