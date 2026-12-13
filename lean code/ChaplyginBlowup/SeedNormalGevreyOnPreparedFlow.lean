import ChaplyginBlowup.SeedFirstRayPacket
import ChaplyginBlowup.SeedTransportSlowTimeGevrey
import ChaplyginBlowup.SeedNormalForcingGevrey

/-! Use the actual material equation for m-m₀ and the small base
coefficients to estimate the same normal at a uniform Gevrey radius. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff BoundedContinuousFunction Topology

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

local notation "Fibre" => AcousticFibre
local notation "Cᵇ" => (Space →ᵇ Fibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 24000000 in
theorem exists_seedNormal_uniformGevrey {L M R τ₀ : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hR : 0 < R) (hτ₀ : 0 ≤ τ₀) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧
      ∀ {T μ Rₖ : ℝ} (hT : 0 < T), 0 ≤ μ → μ*T ≤ τ₀ →
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        ∀ (w : Flow) (Z : Word → Trace T Cᵇ) (X m : SpaceTime → Space),
          (∀ (t : I) x, w.v t x = (Z [] t x).snd) →
          (∀ l t x, HasFDerivAt (Z l t : Space → Fibre)
            (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
          (∀ t : I, SpatialGevreySup (Z [] t : Space → Fibre) (L*μ) R ∧
            SpatialGevreyL2 (Z [] t : Space → Fibre) (M*μ) R) →
          ContDiffOn ℝ ∞ (Function.uncurry w.v) S → ContDiffOn ℝ ∞ m S →
          SeedNormalGeometry T w X m →
          (∀ t ∈ I, ∀ x, Rₖ < ‖x‖ → w.v t x = 0) →
          ∀ t : I, SpatialGevreyL2 (fun x => m (t,x)-axis 0) C q := by
  let CP := ∑ i : Fin 3, ‖seedTransportPrincipal i‖
  let CQ := ∑ i : Fin 3, ‖seedAdjointNormalColumn i‖
  let B := 1+CP*L+CQ*(4*R*L)
  have hCP : 0 ≤ CP := Finset.sum_nonneg fun i _ => norm_nonneg (seedTransportPrincipal i)
  have hCQ : 0 ≤ CQ := Finset.sum_nonneg fun i _ => norm_nonneg (seedAdjointNormalColumn i)
  have hB : 0 < B := by dsimp only [B]; positivity
  let F₀ := (∑ i : Fin 3, ‖(ContinuousLinearMap.apply ℝ Fibre (seedVectorStateEmbedding (axis 0))).comp
    (seedAdjointNormalColumn i)‖)*(4*R*M)
  have hF₀ : 0 ≤ F₀ := by dsimp only [F₀]; positivity
  obtain ⟨A,Q₀,hA,hQ₀,hEnergy⟩ :=
    exists_seedTransport_fixedSlowTimeGevrey hB (show 0 < 4*R by positivity) hτ₀
  let P₂ := WithLp.sndL 2 ℝ ℝ Space
  let C := 1+‖P₂‖*A*F₀*τ₀
  refine ⟨C,Q₀*(1+12*(4*R)),by dsimp only [C]; positivity,by positivity,?_⟩
  intro T μ Rₖ hT hμ hSlow I S w Z X m hState hZ hBudget hv hm hNormal hOff
  obtain ⟨P,Q,hPs,hQs,hP,hQ,hSymP,hSym,hLower,hPbd,hQbd⟩ :=
    exists_seedNormalTransport_coefficientTraces Z hZ
  have hCoeff (i : Fin 3) : ‖seedTransportPrincipal i‖ ≤ CP :=
    Finset.single_le_sum (fun j (_ : j ∈ (univ : Finset (Fin 3))) =>
      norm_nonneg (seedTransportPrincipal j)) (Finset.mem_univ i)
  have hZBound (l : Word) (t : I) :
      ‖Z l t‖ ≤ L*μ*R^l.length*(l.length.factorial:ℝ)^2 := by
    have hB₀ : 0 ≤ L*μ*R^l.length*(l.length.factorial:ℝ)^2 := by positivity
    apply (BoundedContinuousFunction.norm_le hB₀).2
    intro x
    rw [congrFun (soundSpatialJets_eq_orderedDerivative _ (fun j y => hZ j t y) l) x]
    exact (hBudget t).1 l x
  have hPBound (i : Fin 3) (l : Word) (t : I) :
      ‖P i (l.map axis) t‖ ≤ (B*μ)*(4*R)^l.length*(l.length.factorial:ℝ)^2 := by
    refine (hPbd i l t).trans ((mul_le_mul_of_nonneg_left (hZBound l t) (norm_nonneg (seedTransportPrincipal i))).trans ?_)
    have h1 : ‖seedTransportPrincipal i‖*L ≤ B := by
      have h := mul_le_mul_of_nonneg_right (hCoeff i) hL.le
      dsimp only [B]
      linarith only [h,hCQ,show 0 ≤ CQ*(4*R*L) by positivity]
    calc
      _ = ((‖seedTransportPrincipal i‖*L)*μ)*R^l.length*(l.length.factorial:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right h1 hμ) (pow_le_pow_left₀ hR.le (by linarith) _)
          (pow_nonneg hR.le _) (mul_nonneg hB.le hμ)) (sq_nonneg _)
  have hQBound (l : Word) (t : I) :
      ‖Q (l.map axis) t‖ ≤ (B*μ)*(4*R)^l.length*(l.length.factorial:ℝ)^2 := by
    refine (hQbd l t).trans ?_
    let d := (L*μ)*(4*R)*(4*R)^l.length*(l.length.factorial:ℝ)^2
    calc
      _ ≤ ∑ i : Fin 3, ‖seedAdjointNormalColumn i‖*d := Finset.sum_le_sum fun i _ => by
        have he := (hZBound (i::l) t).trans (seedGevrey_succ_factor_le (mul_nonneg hL.le hμ) hR.le l.length)
        exact mul_le_mul_of_nonneg_left he (norm_nonneg (seedAdjointNormalColumn i))
      _ = (CQ*(4*R*L)*μ)*(4*R)^l.length*(l.length.factorial:ℝ)^2 := by
        rw [← Finset.sum_mul]
        dsimp only [CQ,d]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith only [show 0 ≤ CP*L by positivity])
          hμ) (pow_nonneg (by positivity) _)) (sq_nonneg _)
  let v := Function.uncurry w.v
  let D (z : SpaceTime) := velocityJacobian v z
  let W (z : SpaceTime) := seedVectorStateEmbedding (m z-axis 0)
  let F (z : SpaceTime) := seedVectorStateEmbedding (-((D z).adjoint (axis 0)))
  have hD : ContDiffOn ℝ ∞ D S := by
    refine ((hv.fderivWithin ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) (m := ∞) (by simp)).clm_comp
      (contDiffOn_const (c := inr ℝ ℝ Space))).congr ?_
    intro z hz
    exact fderiv_spaceSlice (hv.differentiableOn (by simp)) hz.1 z.2
  let J := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv
  have hJ : ContDiffOn ℝ ∞ (fun z => (D z).adjoint) S := J.contDiff.comp_contDiffOn hD
  have hF : ContDiffOn ℝ ∞ F S :=
    seedVectorStateEmbedding.contDiff.comp_contDiffOn
      ((hJ.clm_apply (contDiffOn_const (c := axis 0))).neg)
  have hW : ContDiffOn ℝ ∞ W S :=
    seedVectorStateEmbedding.contDiff.comp_contDiffOn (hm.sub contDiffOn_const)
  let K := Metric.closedBall (0:Space) Rₖ
  have hₖ (x : Space) (hx : x ∉ K) : Rₖ < ‖x‖ := by
    simpa only [K,Metric.mem_closedBall,dist_zero_right,not_le] using hx
  have hWS (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ K) : W (t,x) = 0 := by
    change seedVectorStateEmbedding (m (t,x)-axis 0) = 0
    rw [(hNormal.exterior hOff t ht x (hₖ x hx)).2,sub_self,map_zero]
  have hFS (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ K) : F (t,x) = 0 := by
    have he : w.v t =ᶠ[𝓝 x] (fun _ => (0:Space)) :=
      Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds (hₖ x hx))
        (fun y hy => hOff t ht y hy)
    change seedVectorStateEmbedding (-((fderiv ℝ (w.v t) x).adjoint (axis 0))) = 0
    have hzero : fderiv ℝ (fun _ : Space => (0:Space)) x = 0 := by simp
    rw [he.fderiv_eq (𝕜 := ℝ),hzero]
    change seedVectorStateEmbedding (-((J 0) (axis 0))) = 0
    rw [map_zero J,zero_apply,neg_zero,map_zero]
  have hV (t : I) : w.v t = fun x => (Z [] t x).snd := funext (hState t)
  have hMat (t : I) (x : Space) :
      fderivWithin ℝ W S (t,x) (1,v (t,x)) = Q [] t x (W (t,x))+F (t,x) := by
    have hz : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ x⟩
    have hd := (seedVectorStateEmbedding.hasFDerivAt.comp_hasFDerivWithinAt ((t:ℝ),x)
      (((hm.differentiableOn (by simp)) ((t:ℝ),x) hz).hasFDerivWithinAt.sub_const (axis 0)))
    have hWd : fderivWithin ℝ W S ((t:ℝ),x) =
        seedVectorStateEmbedding.comp (fderivWithin ℝ m S ((t:ℝ),x)) :=
      hd.fderivWithin (((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) _ hz)
    rw [hWd,comp_apply]
    have hc := hNormal.material ((t:ℝ),x) hz
    let M := (fderiv ℝ (w.v t) x).adjoint
    change fderivWithin ℝ m S ((t:ℝ),x) (1,v (t,x)) = -(M (m (t,x))) at hc
    have hQL := hLower t x (W (t,x))
    change Q [] t x (W (t,x)) = seedVectorStateEmbedding
      (-((fderiv ℝ (fun y => (Z [] t y).snd) x).adjoint (m (t,x)-axis 0))) at hQL
    rw [← hV t] at hQL
    rw [hc,hQL]
    change seedVectorStateEmbedding (-(M (m (t,x)))) =
      seedVectorStateEmbedding (-(M (m (t,x)-axis 0)))+seedVectorStateEmbedding (-(M (axis 0)))
    rw [← map_add,map_sub]
    congr 1
    abel
  have hInitial : SpatialGevreyL2 (fun x => W (0,x)) 0 (4*R) := by
    have he : (fun x => W (0,x)) = (fun _ => (0:Fibre)) := by
      funext x
      change seedVectorStateEmbedding (m (0,x)-axis 0) = 0
      rw [hNormal.initial,sub_self,map_zero]
    rw [he]
    intro l
    have hzero : orderedDerivative (l.map axis) (fun _ : Space => (0:Fibre)) = 0 := by
      cases l with
      | nil => rfl
      | cons i l =>
        funext x
        rw [orderedDerivative_const_nonempty _ _ (by simp)]
    rw [hzero]
    exact ⟨MemLp.zero,by simp⟩
  have hForce (t : I) : SpatialGevreyL2 (fun x => F (t,x)) (F₀*μ) (4*R) := by
    have hS := soundSpatialJets_contDiff _ (fun l x => hZ l t x) []
    have h := seedNormalForcing_spatialGevrey hS (axis 0) (mul_nonneg hM.le hμ) hR.le (hBudget t).2
    have he : (fun x => F (t,x)) = fun x =>
        seedVectorStateEmbedding (-(velocityJacobian (fun z => (Z [] t z.2).snd) (0,x)).adjoint (axis 0)) := by
      funext x
      change seedVectorStateEmbedding (-((fderiv ℝ (w.v t) x).adjoint (axis 0))) =
        seedVectorStateEmbedding (-((fderiv ℝ (fun y => (Z [] t y).snd) x).adjoint (axis 0)))
      rw [hV t]
    rw [he]
    convert h using 1
    dsimp only [F₀,seedNormalForcingMap]
    ring
  have hOut := hEnergy (Rd := 4*R) le_rfl hT hμ hSlow (M₀ := 0) (G₀ := F₀*μ) (show (0:ℝ) ≤ 0 from le_rfl) (mul_nonneg hF₀ hμ)
    P Q hPs hQs hP hQ hSym hPBound hQBound (isCompact_closedBall 0 Rₖ)
    W F v hW hF hWS hFS (fun t i x u => by
      rw [hSymP]
      change -((Z [] t x).snd i) • u = -(w.v t x i) • u
      rw [hState t x]) hMat hInitial hForce
  intro t
  have hSmooth : ContDiff ℝ ∞ (fun y => W (t,y)) := contDiffOn_univ.mp
    (hW.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨t.property,mem_univ y⟩))
  have hResult := (hOut t).postcomp hSmooth P₂
  have he : (P₂ : Fibre → Space) ∘ (fun x => W (t,x)) = fun x => m (t,x)-axis 0 := rfl
  rw [he] at hResult
  apply spatialGevreyL2_mono (by have ht := t.property.1; positivity) (by positivity) _ le_rfl hResult
  have hμt : μ*(t:ℝ) ≤ τ₀ := (mul_le_mul_of_nonneg_left t.property.2 hμ).trans hSlow
  dsimp only [C]
  calc
    _ = (‖P₂‖*A*F₀)*(μ*(t:ℝ)) := by ring
    _ ≤ ‖P₂‖*A*F₀*τ₀ := mul_le_mul_of_nonneg_left hμt (by positivity)
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

end ChaplyginBlowup.Seed
