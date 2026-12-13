import ChaplyginBlowup.SpatialWeakLocalProduct
import ChaplyginBlowup.FiniteSpatialCoordinateJets
import ChaplyginBlowup.TimeL2OrderedSpatialProduct
import ChaplyginBlowup.ProductL2Slices
import ChaplyginBlowup.WeakSobolevWordSupremum
import ChaplyginBlowup.OpenAIGeometry.LpParameterIntegral

/-! Spatial products of genuine time-L² fields. Leibniz terms with
high derivatives of a coefficient can use spatial L² on that coefficient
and spatial L∞ on the lower solution derivatives. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E]

local notation "L²" => HilbertSpatialL2 E
local notation "τ" => timeMeasure
local notation "μ" => (volume : Measure Space)

def timeL2CoefficientProductMemLp {T : ℝ} (A : (ℝ × Space) → E →L[ℝ] E) (u : TimeL2 T L²) : Prop :=
  MemLp (fun z => A z (productL2Slices.symm u z)) 2 ((τ T).prod μ)

def timeL2CoefficientProduct {T : ℝ} (A : (ℝ × Space) → E →L[ℝ] E) (u : TimeL2 T L²)
    (h : timeL2CoefficientProductMemLp A u) : TimeL2 T L² :=
  productL2Slices (h.toLp _)

theorem timeL2CoefficientProduct_ae {T : ℝ} (A : (ℝ × Space) → E →L[ℝ] E)
    (u : TimeL2 T L²) (h : timeL2CoefficientProductMemLp A u) :
    ∀ᵐ t ∂τ T, ∀ᵐ x ∂μ, timeL2CoefficientProduct A u h t x = A (t,x) (u t x) := by
  let f : JointL2 E (τ T) μ := productL2Slices.symm u
  let g : JointL2 E (τ T) μ := h.toLp _
  have hu : productL2Slices f = u := productL2Slices.apply_symm_apply u
  have hval : (g : (ℝ × Space) → E) =ᵐ[(τ T).prod μ] fun z => A z (f z) := MemLp.coeFn_toLp h
  filter_upwards [productL2Slices_ae g,productL2Slices_ae f,Measure.ae_ae_of_ae_prod hval]
    with t hg hf hp
  rw [hu] at hf
  filter_upwards [hg,hf,hp] with x hx hv hw
  exact hx.trans (hw.trans (congrArg (A (t,x)) hv.symm))

theorem isSpatialWeakDerivative_timeL2CoefficientProduct {T : ℝ} {e : Space}
    {A A₁ : (ℝ × Space) → E →L[ℝ] E}
    (hA : ∀ᵐ t ∂τ T, ContDiff ℝ ∞ (fun x => A (t,x)))
    (hA₁ : ∀ᵐ t ∂τ T, ∀ x, A₁ (t,x) = fderiv ℝ (fun y => A (t,y)) x e)
    {u w : TimeL2 T L²} (hw : ∀ᵐ t ∂τ T, IsSpatialWeakDerivative e (u t) (w t))
    (hAu : timeL2CoefficientProductMemLp A u) (hAw : timeL2CoefficientProductMemLp A w)
    (hA₁u : timeL2CoefficientProductMemLp A₁ u) :
    ∀ᵐ t ∂τ T, IsSpatialWeakDerivative e (timeL2CoefficientProduct A u hAu t)
      ((timeL2CoefficientProduct A w hAw+timeL2CoefficientProduct A₁ u hA₁u) t) := by
  let a := timeL2CoefficientProduct A u hAu
  let b := timeL2CoefficientProduct A w hAw
  let c := timeL2CoefficientProduct A₁ u hA₁u
  change ∀ᵐ t ∂τ T, IsSpatialWeakDerivative e (a t) ((b+c) t)
  filter_upwards [hw,hA,hA₁,timeL2CoefficientProduct_ae A u hAu,timeL2CoefficientProduct_ae A w hAw,
    timeL2CoefficientProduct_ae A₁ u hA₁u,Lp.coeFn_add b c] with t hwt hAt hA₁t ha hb hc hadd
  let C (x : Space) := A (t,x)
  have hc₁ : (c t : Space → E) =ᵐ[μ] fun x => fderiv ℝ C x e (u t x) :=
    hc.mono fun x hx => hx.trans (congrArg (fun L : E →L[ℝ] E => L (u t x)) (hA₁t x))
  have ha₂ := (Lp.memLp (a t)).ae_eq ha
  have hb₂ := (Lp.memLp (b t)).ae_eq hb
  have hc₂ := (Lp.memLp (c t)).ae_eq hc₁
  have haVal : a t = ha₂.toLp _ := Lp.ext (EventuallyEq.trans ha (EventuallyEq.symm (MemLp.coeFn_toLp ha₂)))
  have hbVal : b t = hb₂.toLp _ := Lp.ext (EventuallyEq.trans hb (EventuallyEq.symm (MemLp.coeFn_toLp hb₂)))
  have hcVal : c t = hc₂.toLp _ := Lp.ext (EventuallyEq.trans hc₁ (EventuallyEq.symm (MemLp.coeFn_toLp hc₂)))
  rw [show (b+c) t = b t+c t from hadd,haVal,hbVal,hcVal]
  exact hwt.local_coefficient hAt ha₂ hb₂ hc₂

set_option maxHeartbeats 8000000 in
theorem exists_timeL2Word_spatialSup {T : ℝ} {k : ℕ}
    (u : List Space → TimeL2 T L²) (hu : HasTimeL2SpatialWeakDerivativesTo k u)
    (l : List Space) (hl : l.length+2 ≤ k) :
    ∃ H : ℝ → ℝ, MemLp H 2 (τ T) ∧ (∀ t, 0 ≤ H t) ∧
      ∀ᵐ t ∂τ T, ∀ᵐ x ∂μ, ‖u l t x‖ ≤ H t := by
  let w (j : List (Fin 3)) := u (j.map axis)
  let U (j : List Space) := coordinateJetEvaluation j w
  have hAxis : ∀ᵐ t ∂τ T, ∀ j : List (Fin 3), j.length < k → ∀ i : Fin 3,
      IsSpatialWeakDerivative (axis i) (w j t) (w (i::j) t) := by
    apply ae_all_iff.mpr
    intro j
    by_cases hj : j.length < k
    · have hAt : ∀ᵐ t ∂τ T, ∀ i : Fin 3, IsSpatialWeakDerivative (axis i) (w j t) (w (i::j) t) :=
        ae_all_iff.mpr fun i => hu (j.map axis) (axis i) (by simpa only [List.length_map] using hj)
      exact hAt.mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ h => (hj h).elim
  have hWeak : HasTimeL2SpatialWeakDerivativesTo k U := fun j e hj =>
    coordinateJetEvaluation_timeL2_finiteWeakDerivative w hAxis j hj e
  have hEq (j : List Space) (hj : j.length ≤ k) : U j = u j := by
    induction j with
    | nil => exact coordinateJetEvaluation_nil w
    | cons e j ih =>
      have hj' : j.length < k := Nat.lt_of_succ_le hj
      have h := hWeak j e hj'
      rw [ih hj'.le] at h
      apply Lp.ext
      filter_upwards [h,hu j e hj'] with t h₁ h₂
      exact h₁.unique h₂
  have hRep (j : List Space) (hj : j.length ≤ k) :
      ∀ᵐ t ∂τ T, u j t = coordinateJetEvaluation j (fun i => w i t) := by
    rw [← hEq j hj]
    exact coordinateJetEvaluation_timeL2_ae w j
  obtain ⟨C,hC,hSup⟩ := exists_weakHilbert_wordEssSupBound (K := E)
  let H (t : ℝ) := C*∑ i : Fin 3, (‖u l t‖+2*‖u (axis i::l) t‖+‖u (axis i::axis i::l) t‖)
  have hMem (j : List Space) : MemLp (fun t => ‖u j t‖) 2 (τ T) := (Lp.memLp (u j)).norm
  have hH : MemLp H 2 (τ T) := by
    apply MemLp.const_mul
    exact memLp_finsetSum _ (fun i _ => ((hMem l).add ((hMem (axis i::l)).const_mul 2)).add
      (hMem (axis i::axis i::l)))
  refine ⟨H,hH,fun t => by dsimp only [H]; positivity,?_⟩
  have hRep₁ : ∀ᵐ t ∂τ T, ∀ i : Fin 3,
      u (axis i::l) t = coordinateJetEvaluation (axis i::l) (fun j => w j t) :=
    ae_all_iff.mpr fun i => hRep (axis i::l) (by simp only [List.length_cons]; omega)
  have hRep₂ : ∀ᵐ t ∂τ T, ∀ i : Fin 3,
      u (axis i::axis i::l) t = coordinateJetEvaluation (axis i::axis i::l) (fun j => w j t) :=
    ae_all_iff.mpr fun i => hRep (axis i::axis i::l) (by simp only [List.length_cons]; omega)
  filter_upwards [hAxis,hRep l (by omega),hRep₁,hRep₂] with t hwt h₀ h₁ h₂
  let J (j : List Space) := coordinateJetEvaluation j (fun i => w i t)
  have hWeakJ (j : List Space) (hj : j.length < k) (e : Space) :
      IsSpatialWeakDerivative e (J j) (J (e::j)) :=
    coordinateJetEvaluation_finiteWeakDerivative (fun i => w i t) hwt j hj e
  exact (hSup J k hWeakJ l hl).1.mono fun x hx => by
    change ‖u l t x‖ ≤ H t
    rw [h₀]
    simpa only [H,h₀,h₁,h₂,J] using hx

theorem timeL2CoefficientProductMemLp_of_bounded {T : ℝ}
    {A : (ℝ × Space) → E →L[ℝ] E} (hA : MemLp A ∞ ((τ T).prod μ))
    (u : TimeL2 T L²) : timeL2CoefficientProductMemLp A u := by
  let f : JointL2 E (τ T) μ := productL2Slices.symm u
  let F (z : (ℝ × Space)) := A z (f z)
  let M := lpNorm A ∞ ((τ T).prod μ)
  change MemLp F 2 ((τ T).prod μ)
  have hEval : Continuous (fun q : (E →L[ℝ] E) × E => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hF : AEStronglyMeasurable F ((τ T).prod μ) :=
    hEval.comp_aestronglyMeasurable (hA.1.prodMk (Lp.aestronglyMeasurable f))
  have hR : MemLp (M • fun z => ‖f z‖) 2 ((τ T).prod μ) := (Lp.memLp f).norm.const_smul M
  refine hR.of_le hF ?_
  filter_upwards [ae_le_lpNorm_exponent_top hA] with z hz
  change ‖F z‖ ≤ ‖M*‖f z‖‖
  rw [Real.norm_of_nonneg (mul_nonneg lpNorm_nonneg (norm_nonneg _))]
  exact ((A z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

private theorem memLp_two_prod_of_slice_majorant
    {F : (ℝ × Space) → E} {T : ℝ} {B : ℝ → ℝ}
    (hF : AEStronglyMeasurable F ((τ T).prod μ)) (hB : MemLp B 2 (timeMeasure T))
    (hSlice : ∀ᵐ t ∂timeMeasure T, MemLp (fun x => F (t,x)) 2 μ ∧
      lpNorm (fun x => F (t,x)) 2 volume ≤ ‖B t‖) :
    MemLp F 2 ((τ T).prod μ) := by
  apply (memLp_two_iff_integrable_sq_norm hF).mpr
  let f (z : (ℝ × Space)) := ‖F z‖^2
  have hf : AEStronglyMeasurable f ((τ T).prod μ) := hF.norm.pow 2
  refine (integrable_prod_iff hf).2 ⟨?_,?_⟩
  · filter_upwards [hSlice] with t ht
    exact (memLp_two_iff_integrable_sq_norm ht.1.1).mp ht.1
  · have hInt := (memLp_two_iff_integrable_sq_norm hB.1).mp hB
    apply hInt.mono' hf.norm.integral_prod_right'
    filter_upwards [hSlice] with t ht
    have rewriteIntegral :
        (∫ x, ‖f (t,x)‖) = (lpNorm (fun x : Space => F (t,x)) 2 volume)^2 := by
      simp only [f,norm_pow,norm_norm]
      rw [EulerLpParameterIntegral.integral_norm_sq_eq _ _ ht.1,toReal_eLpNorm ht.1.1]
    rw [rewriteIntegral,Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ lpNorm_nonneg ht.2 2

set_option maxHeartbeats 8000000 in
theorem timeL2CoefficientProductMemLp_of_highCoefficient {T : ℝ}
    {A : (ℝ × Space) → E →L[ℝ] E} (hA : AEStronglyMeasurable A ((τ T).prod μ))
    {K : ℝ} (hK : 0 ≤ K)
    (hSlice : ∀ᵐ t ∂timeMeasure T,
      MemLp (fun x => A (t,x)) 2 μ ∧ lpNorm (fun x => A (t,x)) 2 volume ≤ K)
    {k : ℕ} (u : List Space → TimeL2 T L²) (hu : HasTimeL2SpatialWeakDerivativesTo k u)
    (l : List Space) (hl : l.length+2 ≤ k) :
    timeL2CoefficientProductMemLp A (u l) := by
  let f : JointL2 E (τ T) μ := productL2Slices.symm (u l)
  let F (z : (ℝ × Space)) := A z (f z)
  have hP : productL2Slices f = u l := productL2Slices.apply_symm_apply (u l)
  have hEval : Continuous (fun q : (E →L[ℝ] E) × E => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hF : AEStronglyMeasurable F ((τ T).prod μ) :=
    hEval.comp_aestronglyMeasurable (hA.prodMk (Lp.aestronglyMeasurable f))
  obtain ⟨H,hH,hH₀,hU⟩ := exists_timeL2Word_spatialSup u hu l hl
  change MemLp F 2 ((τ T).prod μ)
  apply memLp_two_prod_of_slice_majorant hF (hH.const_mul K)
  have hSliceRep : ∀ᵐ t ∂τ T, ∀ᵐ x ∂μ, u l t x = f (t,x) := by
    rw [← hP]
    exact productL2Slices_ae f
  filter_upwards [hSlice,hU,hSliceRep,hA.prodMk_left,(Lp.aestronglyMeasurable f).prodMk_left]
    with t hAt hUt hRep hAs hFs
  let g (x : Space) := ‖A (t,x)‖
  let R := H t • g
  have hR : MemLp R 2 μ := hAt.1.norm.const_smul (H t)
  have hPt : ∀ᵐ x ∂volume, ‖F (t,x)‖ ≤ R x := by
    filter_upwards [hUt,hRep] with x hx hr
    change ‖A (t,x) (f (t,x))‖ ≤ H t*‖A (t,x)‖
    rw [← hr,mul_comm]
    exact (A (t,x)).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hFslice : MemLp (fun x => F (t,x)) 2 μ := hR.of_le
    (hEval.comp_aestronglyMeasurable (hAs.prodMk hFs)) (hPt.mono fun x hx => hx.trans (Real.le_norm_self _))
  refine ⟨hFslice,?_⟩
  have hNorm : lpNorm (fun x => F (t,x)) 2 volume ≤ lpNorm R 2 volume := by
    rw [← toReal_eLpNorm hFslice.1,← toReal_eLpNorm hR.1]
    exact ENNReal.toReal_mono hR.eLpNorm_ne_top
      (eLpNorm_mono_ae (hPt.mono fun x hx => hx.trans (Real.le_norm_self _)))
  have hCompute : lpNorm R 2 volume = H t*lpNorm (fun x => A (t,x)) 2 volume := by
    change lpNorm (H t • g) 2 volume = _
    rw [lpNorm_const_smul]
    change ‖H t‖ * lpNorm (fun x => ‖A (t,x)‖) 2 volume = _
    rw [Real.norm_of_nonneg (hH₀ t),lpNorm_norm hAt.1.1]
  rw [hCompute] at hNorm
  exact hNorm.trans (by
    simpa only [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg hK (hH₀ t)),mul_comm] using
      mul_le_mul_of_nonneg_left hAt.2 (hH₀ t))

set_option maxHeartbeats 10000000 in
/-- Form the actual product up to order n when only the derivatives
through order n-2 act as bounded multipliers. The top derivatives
use the spatial L² and lower-solution L∞ bounds. -/
theorem exists_timeL2_spatialJets_of_localCoefficient_readout {T : ℝ} {n : ℕ} (hn : 4 ≤ n)
    (A : List Space → (ℝ × Space) → E →L[ℝ] E)
    (hMeas : ∀ l, AEStronglyMeasurable (A l) ((τ T).prod μ))
    (hSmooth : ∀ l, ∀ᵐ t ∂τ T, ContDiff ℝ ∞ (fun x => A l (t,x)))
    (hDer : ∀ l e, ∀ᵐ t ∂τ T, ∀ x, A (e::l) (t,x) = fderiv ℝ (fun y => A l (t,y)) x e)
    (hBound : ∀ l : List Space, l.length ≤ n-2 → MemLp (A l) ∞ ((τ T).prod μ))
    (hSpatial : ∀ l : List Space, n-2 < l.length → l.length ≤ n →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ t ∂τ T, MemLp (fun x => A l (t,x)) 2 μ ∧
        lpNorm (fun x => A l (t,x)) 2 μ ≤ K)
    (U : List Space → TimeL2 T L²) (hU : HasTimeL2SpatialWeakDerivativesTo n U) :
    ∃ V : List Space → TimeL2 T L², HasTimeL2SpatialWeakDerivativesTo n V ∧
      ∀ l : List Space, l.length ≤ n → ∀ᵐ t ∂τ T, ∀ᵐ x ∂μ, V l t x =
        ((derivativePartitions l).map (fun p => A p.1 (t,x) (U p.2 t x))).sum := by
  classical
  have hMem (p q : List Space) (h : p.length+q.length ≤ n) :
      timeL2CoefficientProductMemLp (A p) (U q) := by
    by_cases hp : p.length ≤ n-2
    · exact timeL2CoefficientProductMemLp_of_bounded (hBound p hp) (U q)
    · obtain ⟨K,hK,hSlice⟩ := hSpatial p (by omega) (by omega)
      exact timeL2CoefficientProductMemLp_of_highCoefficient (hMeas p) hK hSlice U hU q (by omega)
  let W (p q : List Space) : TimeL2 T L² :=
    if h : p.length+q.length ≤ n then timeL2CoefficientProduct (A p) (U q) (hMem p q h) else 0
  let V (l : List Space) := ((derivativePartitions l).map (fun p => W p.1 p.2)).sum
  have hW (p q : List Space) (h : p.length+q.length ≤ n) :
      W p q = timeL2CoefficientProduct (A p) (U q) (hMem p q h) := dif_pos h
  refine ⟨V,?_,?_⟩
  · intro l e hl
    let P (p : List Space × List Space) := W p.1 p.2
    let Q (p : List Space × List Space) := W (e::p.1) p.2
    let R (p : List Space × List Space) := W p.1 (e::p.2)
    have hProduct (p : List Space × List Space) (hp : p ∈ derivativePartitions l) :
        ∀ᵐ t ∂τ T, IsSpatialWeakDerivative e (P p t) ((Q p+R p) t) := by
      have hLen := derivativePartitions_length hp
      have hP : p.1.length+p.2.length ≤ n := by omega
      have hQ : (e::p.1).length+p.2.length ≤ n := by simp only [List.length_cons]; omega
      have hR : p.1.length+(e::p.2).length ≤ n := by simp only [List.length_cons]; omega
      have h := isSpatialWeakDerivative_timeL2CoefficientProduct (hSmooth p.1) (hDer p.1 e)
        (hU p.2 e (by omega)) (hMem _ _ hP) (hMem _ _ hR) (hMem _ _ hQ)
      simpa only [P,Q,R,hW _ _ hP,hW _ _ hQ,hW _ _ hR,add_comm] using h
    have hSum (s : List (List Space × List Space)) (hs : ∀ p ∈ s, p ∈ derivativePartitions l) :
        ∀ᵐ t ∂τ T, IsSpatialWeakDerivative e ((s.map P).sum t)
          (((s.map (fun p => Q p+R p)).sum : TimeL2 T L²) t) := by
      induction s with
      | nil =>
        simp only [List.map_nil,List.sum_nil]
        filter_upwards [Lp.coeFn_zero L² 2 (τ T)] with t ht
        rw [show (0 : TimeL2 T L²) t = 0 from ht]
        intro φ
        simp
      | cons p s ih =>
        simp only [List.map_cons,List.sum_cons]
        filter_upwards [hProduct p (hs p List.mem_cons_self),
          ih (fun q hq => hs q (List.mem_cons_of_mem _ hq)),
          Lp.coeFn_add (P p) (s.map P).sum,
          Lp.coeFn_add (Q p+R p) (s.map (fun q => Q q+R q)).sum] with t hp hs h₀ h₁
        rw [show (P p+(s.map P).sum) t = P p t+(s.map P).sum t from h₀,
          show ((Q p+R p)+(s.map (fun q => Q q+R q)).sum) t =
            (Q p+R p) t+(s.map (fun q => Q q+R q)).sum t from h₁]
        exact hp.add hs
    have hNext : V (e::l) = ((derivativePartitions l).map (fun p => Q p+R p)).sum := by
      unfold V
      simp only [derivativePartitions,List.map_append,List.map_map,List.sum_append,Function.comp_def]
      change ((derivativePartitions l).map Q).sum+((derivativePartitions l).map R).sum = _
      rw [List.sum_map_add]
    rw [hNext]
    exact hSum (derivativePartitions l) (fun _ hp => hp)
  · intro l hl
    let B (p : List Space × List Space) := W p.1 p.2
    let F (p : List Space × List Space) (t : ℝ) (x : Space) := A p.1 (t,x) (U p.2 t x)
    have hRep (p : List Space × List Space) (hp : p ∈ derivativePartitions l) :
        ∀ᵐ t ∂τ T, ∀ᵐ x ∂μ, B p t x = F p t x := by
      have h := (derivativePartitions_length hp).trans_le hl
      change ∀ᵐ t ∂τ T, ∀ᵐ x ∂μ, W p.1 p.2 t x = _
      rw [hW p.1 p.2 h]
      exact timeL2CoefficientProduct_ae _ _ _
    have hSum (s : List (List Space × List Space)) (hs : ∀ p ∈ s, p ∈ derivativePartitions l) :
        ∀ᵐ t ∂τ T, ∀ᵐ x ∂μ, (s.map B).sum t x = (s.map (fun p => F p t x)).sum := by
      induction s with
      | nil =>
        simp only [List.map_nil,List.sum_nil]
        filter_upwards [Lp.coeFn_zero L² 2 (τ T)] with t ht
        rw [show (0 : TimeL2 T L²) t = 0 from ht]
        exact Lp.coeFn_zero E 2 μ
      | cons p s ih =>
        simp only [List.map_cons,List.sum_cons]
        filter_upwards [hRep p (hs p List.mem_cons_self),ih (fun q hq => hs q (List.mem_cons_of_mem _ hq)),
          Lp.coeFn_add (B p) (s.map B).sum] with t hp hs hAdd
        change (B p+(s.map B).sum) t = B p t+(s.map B).sum t at hAdd
        rw [hAdd]
        filter_upwards [hp,hs,Lp.coeFn_add (B p t) ((s.map B).sum t)] with x hp hs hSum
        change (B p t+(s.map B).sum t) x = B p t x+(s.map B).sum t x at hSum
        rw [hSum,hp,hs]
    exact hSum (derivativePartitions l) (fun _ hp => hp)

theorem exists_timeL2_spatialJets_of_localCoefficient {T : ℝ} {n : ℕ} (hn : 4 ≤ n)
    (A : List Space → (ℝ × Space) → E →L[ℝ] E)
    (hMeas : ∀ l, AEStronglyMeasurable (A l) ((τ T).prod μ))
    (hSmooth : ∀ l, ∀ᵐ t ∂τ T, ContDiff ℝ ∞ (fun x => A l (t,x)))
    (hDer : ∀ l e, ∀ᵐ t ∂τ T, ∀ x, A (e::l) (t,x) = fderiv ℝ (fun y => A l (t,y)) x e)
    (hBound : ∀ l : List Space, l.length ≤ n-2 → MemLp (A l) ∞ ((τ T).prod μ))
    (hSpatial : ∀ l : List Space, n-2 < l.length → l.length ≤ n →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ t ∂τ T, MemLp (fun x => A l (t,x)) 2 μ ∧
        lpNorm (fun x => A l (t,x)) 2 μ ≤ K)
    (U : List Space → TimeL2 T L²) (hU : HasTimeL2SpatialWeakDerivativesTo n U) :
    ∃ V : List Space → TimeL2 T L², HasTimeL2SpatialWeakDerivativesTo n V ∧
      ∀ᵐ t ∂τ T, ∀ᵐ x ∂μ, V [] t x = A [] (t,x) (U [] t x) := by
  obtain ⟨V,hV,hRep⟩ := exists_timeL2_spatialJets_of_localCoefficient_readout hn
    A hMeas hSmooth hDer hBound hSpatial U hU
  refine ⟨V,hV,?_⟩
  simpa only [derivativePartitions,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
    hRep [] (Nat.zero_le n)

end ChaplyginBlowup.TimeSobolev
