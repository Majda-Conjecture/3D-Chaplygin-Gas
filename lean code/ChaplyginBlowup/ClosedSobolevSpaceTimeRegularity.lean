import ChaplyginBlowup.ClosedSobolevRepresentativeTimeDerivative
import ChaplyginBlowup.FiniteSpatialSobolevContinuousDerivative
import ChaplyginBlowup.JointFromTimeDerivatives
import ChaplyginBlowup.SpatialWeakCoordinateWords

/-! Recover the actual first and second joint derivatives from classical
time derivatives of the Sobolev words. The temporal lift does not
differentiate the chosen representatives outside the closed interval. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff BoundedContinuousFunction Topology

namespace ChaplyginBlowup
open Acoustic TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private def evaluateSobolevPath {T : ℝ} (hT : 0 ≤ T) (F : Trace T (Space →ᵇ E))
    (z : SpaceTime) : E :=
  F (projIcc 0 T hT z.1) z.2

private theorem evaluateSobolevPath_continuous {T : ℝ} (hT : 0 ≤ T) (F : Trace T (Space →ᵇ E)) :
    Continuous (evaluateSobolevPath hT F) :=
  continuous_eval.comp
    ((F.continuous.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)

set_option maxHeartbeats 9000000 in
private theorem hasFDerivWithinAt_evaluateSobolevWord
    {T : ℝ} (hT : 0 < T) {m : ℕ}
    (U : List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (B : List Space → Trace T (Space →ᵇ E))
    (hB : ∀ l : List Space, l.length+2 ≤ m → ∀ t, (U l t : Space → E) =ᵐ[volume] (B l t : Space → E))
    (V : Trace T (Space →ᵇ E))
    (l : List Space) (hl : l.length+3 ≤ m)
    (hRate : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le (B l)) (V t) (Icc 0 T) (t:ℝ)) :
    let a := evaluateSobolevPath hT.le V
    let f := evaluateSobolevPath hT.le (B l)
    let D (z : SpaceTime) := (fst ℝ ℝ Space).smulRight (a z)+
      ∑ i : Fin 3, ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (snd ℝ ℝ Space)).smulRight
        (evaluateSobolevPath hT.le (B (axis i::l)) z)
    ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space),
      HasFDerivWithinAt f (D z) (Icc 0 T ×ˢ (univ : Set Space)) z := by
  intro a f D z hz
  let t : Icc (0:ℝ) T := ⟨z.1,hz.1⟩
  have hTder (s : ℝ) (hs : s ∈ Icc 0 T) (x : Space) :
      HasDerivWithinAt (fun r => f (r,x)) (a (s,x)) (Icc 0 T) s := by
    have h := (BoundedContinuousFunction.evalCLM ℝ x).hasFDerivAt.comp_hasDerivWithinAt s (hRate ⟨s,hs⟩)
    change HasDerivWithinAt (fun r => f (r,x)) (V ⟨s,hs⟩ x) (Icc 0 T) s at h
    simpa only [a,evaluateSobolevPath,projIcc_of_mem hT.le hs] using h
  have hX : (fun x => f (z.1,x)) = (B l t : Space → E) := by
    funext x
    simp only [f,evaluateSobolevPath,projIcc_of_mem hT.le hz.1,t]
  have hSpace := hasFDerivAt_finiteSobolev_boundedSpatialWord (fun k => U k t) (hU t)
    (fun k => B k t) (fun k hk => hB k hk t) l hl z.2
  rw [← hX] at hSpace
  have h := hasFDerivWithinAt_of_time_and_space (convex_Icc (0:ℝ) T)
    (evaluateSobolevPath_continuous hT.le V).continuousOn hTder hz.1 hSpace
  have hEq : f = Function.uncurry (fun s x => f (s,x)) := by
    funext q
    cases q
    rfl
  have hD : D z = (fst ℝ ℝ Space).smulRight (a z)+
      (∑ i : Fin 3, (EuclideanSpace.proj i : Space →L[ℝ] ℝ).smulRight (B (axis i::l) t z.2)).comp
        (snd ℝ ℝ Space) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [D,evaluateSobolevPath,projIcc_of_mem hT.le hz.1,t,add_apply,smulRight_apply,
      sum_apply,comp_apply]
  rw [hD,hEq]
  exact h

private theorem contDiffOn_one_of_sobolevWordRates
    {T : ℝ} (hT : 0 < T) {m : ℕ}
    (U : List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (B : List Space → Trace T (Space →ᵇ E))
    (hB : ∀ l : List Space, l.length+2 ≤ m → ∀ t, (U l t : Space → E) =ᵐ[volume] (B l t : Space → E))
    (V : Trace T (Space →ᵇ E)) (l : List Space) (hl : l.length+3 ≤ m)
    (hRate : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le (B l)) (V t) (Icc 0 T) (t:ℝ)) :
    ContDiffOn ℝ 1 (evaluateSobolevPath hT.le (B l)) (Icc 0 T ×ˢ (univ : Set Space)) := by
  let S := Icc 0 T ×ˢ (univ : Set Space)
  let Lₜ := smulRightL ℝ SpaceTime E (fst ℝ ℝ Space)
  let L (i : Fin 3) := smulRightL ℝ SpaceTime E ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (snd ℝ ℝ Space))
  let D (z : SpaceTime) := Lₜ (evaluateSobolevPath hT.le V z)+
    ∑ i : Fin 3, L i (evaluateSobolevPath hT.le (B (axis i::l)) z)
  have hS := (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set Space))
  have hD (z : SpaceTime) (hz : z ∈ S) :=
    hasFDerivWithinAt_evaluateSobolevWord hT U hU B hB V l hl hRate z hz
  have hc : Continuous D := (Lₜ.continuous.comp (evaluateSobolevPath_continuous hT.le V)).add
    (continuous_finsetSum _ fun i _ => (L i).continuous.comp (evaluateSobolevPath_continuous hT.le (B (axis i::l))))
  change ContDiffOn ℝ ((0:ℕ∞ω)+1) _ S
  refine (contDiffOn_succ_iff_fderivWithin hS).mpr ⟨fun z hz => (hD z hz).differentiableWithinAt,by simp,?_⟩
  apply (contDiffOn_zero.mpr hc.continuousOn).congr
  exact fun z hz => (hD z hz).fderivWithin (hS z hz)

set_option maxHeartbeats 12500000 in
theorem exists_contDiffOn_two_of_spatialSobolevTimePaths {T : ℝ} (hT : 0 < T)
    {m : ℕ} (hm : 4 ≤ m)
    (U V W : List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hV : ∀ t, HasSpatialWeakDerivativesTo m (fun l => V l t))
    (hW : ∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t))
    (hUV : ∀ (l : List Space), l.length ≤ m → ∀ t : Icc (0:ℝ) T,
      HasDerivWithinAt (traceExtension hT.le (U l)) (V l t) (Icc 0 T) (t:ℝ))
    (hVW : ∀ (l : List Space), l.length ≤ m → ∀ t : Icc (0:ℝ) T,
      HasDerivWithinAt (traceExtension hT.le (V l)) (W l t) (Icc 0 T) (t:ℝ)) :
    ∃ B C D : List Space → Trace T (Space →ᵇ E),
      (∀ (l : List Space), l.length+2 ≤ m → ∀ t,
        ((U l t : Space → E) =ᵐ[volume] (B l t : Space → E)) ∧
        ((V l t : Space → E) =ᵐ[volume] (C l t : Space → E)) ∧
        ((W l t : Space → E) =ᵐ[volume] (D l t : Space → E))) ∧
      (∀ (l : List Space), l.length+2 ≤ m → ∀ t : Icc (0:ℝ) T,
        HasDerivWithinAt (traceExtension hT.le (B l)) (C l t) (Icc 0 T) (t:ℝ) ∧
        HasDerivWithinAt (traceExtension hT.le (C l)) (D l t) (Icc 0 T) (t:ℝ)) ∧
      ContDiffOn ℝ 2 (fun z : SpaceTime => B [] (projIcc 0 T hT.le z.1) z.2)
        (Icc 0 T ×ˢ (univ : Set Space)) := by
  obtain ⟨B,hB⟩ := exists_finiteSobolev_boundedSpatialTrace m U hU
  obtain ⟨C,hC⟩ := exists_finiteSobolev_boundedSpatialTrace m V hV
  obtain ⟨D,hD⟩ := exists_finiteSobolev_boundedSpatialTrace m W hW
  have hTime (l : List Space) (hl : l.length+2 ≤ m) (t : Icc (0:ℝ) T) :=
    hasDerivWithinAt_boundedSpatialRepresentative_of_closedTrace hT (U l) (V l) (B l) (C l)
      (hUV l (by omega)) (hB l hl) (hC l hl) t
  have hTime' (l : List Space) (hl : l.length+2 ≤ m) (t : Icc (0:ℝ) T) :=
    hasDerivWithinAt_boundedSpatialRepresentative_of_closedTrace hT (V l) (W l) (C l) (D l)
      (hVW l (by omega)) (hC l hl) (hD l hl) t
  refine ⟨B,C,D,fun l hl t => ⟨hB l hl t,hC l hl t,hD l hl t⟩,fun l hl t => ⟨hTime l hl t,hTime' l hl t⟩,?_⟩
  let S := Icc 0 T ×ˢ (univ : Set Space)
  have hS := (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set Space))
  let Lₜ := smulRightL ℝ SpaceTime E (fst ℝ ℝ Space)
  let L (i : Fin 3) := smulRightL ℝ SpaceTime E ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (snd ℝ ℝ Space))
  let F (z : SpaceTime) := Lₜ (evaluateSobolevPath hT.le (C []) z)+
    ∑ i : Fin 3, L i (evaluateSobolevPath hT.le (B [axis i]) z)
  have hn : ([] : List Space).length+3 ≤ m := by simpa using (show 3 ≤ m by omega)
  have hJ (z : SpaceTime) (hz : z ∈ S) := hasFDerivWithinAt_evaluateSobolevWord hT
    U hU B hB (C []) [] hn (hTime [] (by simpa using (show 2 ≤ m by omega))) z hz
  have hV₁ := contDiffOn_one_of_sobolevWordRates hT V hV C hC (D []) [] hn
    (hTime' [] (by simpa using (show 2 ≤ m by omega)))
  have hSpace (i : Fin 3) := contDiffOn_one_of_sobolevWordRates hT U hU B hB (C [axis i])
    [axis i] (by simpa using hm) (hTime [axis i] (by simpa using (show 3 ≤ m by omega)))
  have hF : ContDiffOn ℝ 1 F S :=
    (Lₜ.contDiff.comp_contDiffOn hV₁).add
      (ContDiffOn.sum (fun i _ => (L i).contDiff.comp_contDiffOn (hSpace i)))
  change ContDiffOn ℝ ((1:ℕ∞ω)+1) (evaluateSobolevPath hT.le (B [])) S
  refine (contDiffOn_succ_iff_fderivWithin hS).mpr ⟨fun z hz => (hJ z hz).differentiableWithinAt,by simp,?_⟩
  apply hF.congr
  exact fun z hz => (hJ z hz).fderivWithin (hS z hz)

set_option maxHeartbeats 10000000 in
theorem contDiff_spatialWord_of_finiteSobolevRepresentatives {m : ℕ}
    (u : List Space → HilbertSpatialL2 E) (hu : HasSpatialWeakDerivativesTo m u)
    (B : List Space → Space →ᵇ E)
    (hB : ∀ l : List Space, l.length+2 ≤ m → (u l : Space → E) =ᵐ[volume] (B l : Space → E))
    (n : ℕ) (l : List Space) (hl : l.length+n+2 ≤ m) :
    ContDiff ℝ n (B l : Space → E) := by
  induction n generalizing l with
  | zero =>
    exact contDiff_zero.mpr (B l).continuous
  | succ n ih =>
    have hD (x : Space) := hasFDerivAt_finiteSobolev_boundedSpatialWord u hu B hB l (by omega) x
    let M (i : Fin 3) := smulRightL ℝ Space E (EuclideanSpace.proj i)
    have hF : fderiv ℝ (B l : Space → E) = fun x => ∑ i : Fin 3, M i (B (axis i::l) x) :=
      funext fun x => (hD x).fderiv
    change ContDiff ℝ (n+1 : ℕ∞ω) (B l : Space → E)
    refine contDiff_succ_iff_fderiv.mpr ⟨fun x => (hD x).differentiableAt,by simp,?_⟩
    rw [hF]
    exact ContDiff.sum (fun i _ => (M i).contDiff.comp
      (ih (axis i::l) (by simp only [List.length_cons]; omega)))

set_option maxHeartbeats 10000000 in
theorem exists_allSpatial_boundedSobolevTimeRepresentatives {T : ℝ}
    (U : List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => U l t)) :
    ∃ B : List Space → Trace T (Space →ᵇ E),
      (∀ l t, (U l t : Space → E) =ᵐ[volume] (B l t : Space → E)) ∧
      ∀ l t, ContDiff ℝ ∞ (B l t : Space → E) := by
  choose C hC using (fun m => exists_finiteSobolev_boundedSpatialTrace m U (hU m))
  let B (l : List Space) := C (l.length+2) l
  have hRep (l : List Space) (t : Icc (0:ℝ) T) :
      (U l t : Space → E) =ᵐ[volume] (B l t : Space → E) := hC (l.length+2) l le_rfl t
  refine ⟨B,hRep,fun l t => contDiff_infty.mpr ?_⟩
  intro n
  exact contDiff_spatialWord_of_finiteSobolevRepresentatives (fun k => U k t)
    (hU (l.length+n+2) t) (fun k => B k t) (fun k _ => hRep k t) n l le_rfl

set_option maxHeartbeats 12000000 in
theorem exists_contDiffOne_actualSpatialWords_of_sobolevTimePaths {T : ℝ} (hT : 0 < T)
    (U V : List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hV : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => V l t))
    (hRate : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (U l)) (V l t) (Icc 0 T) (t:ℝ)) :
    ∃ B : List Space → Trace T (Space →ᵇ E),
      (∀ l t, (U l t : Space → E) =ᵐ[volume] (B l t : Space → E)) ∧
      (∀ l t, ContDiff ℝ ∞ (B l t : Space → E)) ∧
      let v (z : SpaceTime) := B [] (projIcc 0 T hT.le z.1) z.2
      ∀ l : List Space, ContDiffOn ℝ 1 (orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) v)
        (Ioo 0 T ×ˢ (univ : Set Space)) := by
  obtain ⟨B,hB,hBs⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives U hU
  obtain ⟨C,hC,_⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives V hV
  let f (l : List Space) := evaluateSobolevPath hT.le (B l)
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let O := Ioo 0 T ×ˢ (univ : Set Space)
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOS : O ⊆ S := fun z hz => ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hTime (l : List Space) (t : I) :=
    hasDerivWithinAt_boundedSpatialRepresentative_of_closedTrace hT (U l) (V l) (B l) (C l)
      (hRate l) (hB l) (hC l) t
  have hC1 (l : List Space) : ContDiffOn ℝ 1 (f l) S :=
    contDiffOn_one_of_sobolevWordRates hT U (hU (l.length+3)) B (fun k _ => hB k)
      (C l) l le_rfl (hTime l)
  have hD (l : List Space) (t : I) (x e : Space) :
      directional e (B l t : Space → E) x = B (e::l) t x := by
    have hd := hasFDerivAt_finiteSobolev_boundedSpatialWord (fun k => U k t) (hU (l.length+3) t)
      (fun k => B k t) (fun k _ => hB k t) l le_rfl x
    have hLine (i : Fin 3) := hU (l.length+3) t l (axis i) (by omega)
    have hEq := (spatialWeakDerivative_of_axis_family (fun i => U (axis i::l) t) hLine e).unique
      (hU (l.length+3) t l e (by omega))
    have hAE : (fun y => ∑ i : Fin 3, e i • B (axis i::l) t y) =ᵐ[volume] (B (e::l) t : Space → E) := by
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 3 => e i • U (axis i::l) t),
        ae_all_iff.mpr (fun i : Fin 3 => Lp.coeFn_smul (e i) (U (axis i::l) t)),
        ae_all_iff.mpr (fun i : Fin 3 => hB (axis i::l) t),hB (e::l) t] with y hsum hs hR ht
      have hsum' : (∑ i : Fin 3, e i • U (axis i::l) t) y = ∑ i, (e i • U (axis i::l) t) y := hsum
      rw [hEq,ht] at hsum'
      rw [hsum']
      apply Finset.sum_congr rfl
      intro i _
      rw [hs i]
      change e i • B (axis i::l) t y = e i • U (axis i::l) t y
      rw [hR i]
    have hValue := Measure.eq_of_ae_eq hAE
      (continuous_finsetSum _ fun i _ => continuous_const.smul (B (axis i::l) t).continuous)
      (B (e::l) t).continuous
    rw [directional,hd.fderiv,ContinuousLinearMap.sum_apply]
    simp only [ContinuousLinearMap.smulRight_apply]
    change (∑ i : Fin 3, e i • B (axis i::l) t x) = B (e::l) t x
    exact congrFun hValue x
  have hClassical (l : List Space) :
      EqOn (orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) (f [])) (f l) O := by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons e l ih =>
      intro z hz
      let t : I := ⟨z.1,Ioo_subset_Icc_self hz.1⟩
      have hNear : ∀ᶠ y in 𝓝 z, y ∈ O := hO.mem_nhds hz
      have hEq : orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) (f []) =ᶠ[𝓝 z] f l :=
        hNear.mono (fun y hy => ih hy)
      change directional (0,e) (orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) (f [])) z = f (e::l) z
      rw [directional,hEq.fderiv_eq (𝕜 := ℝ)]
      have hJoint := ((hC1 l).mono hOS).contDiffAt (hO.mem_nhds hz)
      have hOuter : HasFDerivAt (f l) (fderiv ℝ (f l) z) (z.1,z.2) :=
        (hJoint.differentiableAt one_ne_zero).hasFDerivAt
      have hTake : HasFDerivAt (fun x : Space => (z.1,x)) (inr ℝ ℝ Space) z.2 :=
        hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2
      have hSlice : HasFDerivAt (fun x => f l (z.1,x))
          ((fderiv ℝ (f l) z).comp (ContinuousLinearMap.inr ℝ ℝ Space)) z.2 :=
        hOuter.comp z.2 hTake
      have hf : (fun x => f l (z.1,x)) = (B l t : Space → E) := by
        funext x
        simp only [f,evaluateSobolevPath,projIcc_of_mem hT.le t.property,t]
      rw [hf] at hSlice
      have h := hD l t z.2 e
      rw [directional,hSlice.fderiv] at h
      simpa only [f,evaluateSobolevPath,projIcc_of_mem hT.le t.property,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply,t] using h
  refine ⟨B,hB,hBs,?_⟩
  intro v l
  exact ((hC1 l).mono hOS).congr (hClassical l)

end ChaplyginBlowup
