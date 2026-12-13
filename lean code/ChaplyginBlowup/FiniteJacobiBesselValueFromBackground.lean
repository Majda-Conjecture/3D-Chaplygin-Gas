import ChaplyginBlowup.JacobiStaticCoefficientFiniteTrace
import ChaplyginBlowup.FiniteJacobiBesselValueTrace
import ChaplyginBlowup.ConjugatingWeightSpatialJets
import ChaplyginBlowup.CoordinateDerivativeTensors

/-! The gained derivative source uses the actual continuous velocity
trace and the fixed weight. The two highest coefficient derivatives
are supplied by the finite Sobolev trace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Sobolev
local notation "μ" => (volume : Measure Space)
local notation "L²c" => Sobolev.SpatialL2

set_option maxHeartbeats 17000000 in
theorem exists_finiteJacobiBesselValue_traceJets_of_velocity_slices {T a R : ℝ} (hT : 0 < T) (hR : 1 ≤ R)
    {v : SpaceTime → Space} (hv : (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x))))
    (i : Fin 3) (n : ℕ) (hn : 3 ≤ n)
    (V : List Space → Trace T (HilbertSpatialL2 Space))
    (hV : ∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => V l t))
    (hV₀ : ∀ t, ∀ᵐ x ∂μ, V [] t x = v (t,x))
    (U : Bool × Fin 3 → List Space → Trace T L²c)
    (hU : ∀ j t, HasSpatialWeakDerivativesTo n (fun l => U j l t))
    (h₀ : ∀ j, U j [] (leftEndpoint hT.le) = 0) :
    ∃ G : List Space → Trace T ScalarL2,
      (∀ t, HasSpatialWeakDerivativesTo (n+1) (fun l => G l t)) ∧
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂μ, G [] t x =
        ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x)*
          ((besselGradientL2 j.2 (U j [] t)) x).re) ∧
      G [] (leftEndpoint hT.le) = 0 ∧
      ∃ (C : Fin 3 → List Space → Trace T ScalarL2)
        (X W : (Bool × Fin 3) → List Space → Trace T L²c),
        (∀ j t, HasSpatialWeakDerivativesTo (n+1) (fun l => C j l t)) ∧
        (∀ j t (l : List Space), l.length ≤ n+1 →
          (C j l t : Space → ℝ) =ᵐ[μ] orderedDerivative l
            (fun x => jacobiBesselValueCoefficient a R v i (true,j) (t,x))) ∧
        (∀ j t, HasSpatialWeakDerivativesTo (n+1) (fun l => X j l t)) ∧
        (∀ j t k, k ≤ n+1 → spatialWordMaximum (fun l => X j l t) k ≤
          max ‖besselGradientL2 j.2‖ (∑ d : Fin 3, ‖besselHessianL2 d j.2‖)*
          spatialWordMaximum (fun l => U j l t) (min k n)) ∧
        (∀ j (l : List Space), l.length ≤ n+1 → ∀ (t : Icc (0:ℝ) T), ∀ᵐ x ∂μ, W j l t x =
          ((derivativePartitions l).map (fun p => orderedDerivative p.1
            (fun y => jacobiBesselValueCoefficient a R v i j (t,y)) x • X j p.2 t x)).sum) ∧
        ∀ l t, G l t = (Complex.reCLM.compLpL 2 μ) (∑ j,W j l t) := by
  let I := Icc (0:ℝ) T
  let g := conjugatingLogGradient a R
  let L := toSpanSingleton ℝ (ContinuousLinearMap.id ℝ ℂ)
  let F (j : Bool × Fin 3) (t : I) (x : Space) := jacobiBesselValueCoefficient a R v i j (t,x)
  let A (j : Bool × Fin 3) (t : I) := L ∘ F j t
  let D := L.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  have hR₀ := zero_lt_one.trans_le hR
  have hg : ContDiff ℝ ∞ g := conjugatingLogGradient_contDiff a hR₀
  have hF (j : Bool × Fin 3) (t : I) : ContDiff ℝ ∞ (F j t) :=
    jacobiBesselValueCoefficient_contDiff_slice (hv t) a hR₀ i j
  have hA (j : Bool × Fin 3) (t : I) : ContDiff ℝ ∞ (A j t) := L.contDiff.comp (hF j t)
  obtain ⟨C,hC,hCRep⟩ := exists_jacobiStaticCoefficient_finiteTrace_slices (a := a) hT hR₀ hv (n+1) V hV hV₀
  obtain ⟨B,hB,_⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a hR₀
  have hFixed (j : Fin 3) (t : I) : A (false,j) t = D ∘ g := rfl
  have hD (l : List Space) (x : Space) : ‖orderedDerivative l (D ∘ g) x‖ ≤ ‖D‖*B l := by
    rw [orderedDerivative_map isOpen_univ l D hg.contDiffOn (mem_univ x)]
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB l x) (norm_nonneg _))
  have hSup (j : Bool × Fin 3) : HasContinuousBoundedSpatialDerivativesTo (n+1-2) (A j) := by
    rcases j with ⟨s,j⟩
    cases s with
    | false =>
      have hField : A (false,j) = fun _ => D ∘ g := funext (hFixed j)
      rw [hField]
      exact HasContinuousBoundedSpatialDerivativesTo.of_timeIndependent (T := T) (n := n+1-2) (D ∘ g)
        (D.contDiff.comp hg) (fun l _ => ⟨‖D‖*B l,hD l⟩)
    | true =>
      have h := hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace
        (by omega : n+1-2+2 ≤ n+1) (C i j) (F (true,j)) (hF (true,j)) (hC i j)
        (fun t => hCRep i j t [] (Nat.zero_le _))
      exact h.map L (hF (true,j))
  have hLow (j : Bool × Fin 3) (l : List Space) (hl : l.length ≤ n+1-2) :
      ∃ P : Trace T (L²c →L[ℝ] L²c), ∀ t u, ∀ᵐ x ∂μ,
        P t u x = orderedDerivative l (A j t) x (u x) := by
    obtain ⟨P,hP,_⟩ := exists_finite_spatialMultiplierTrace (A j) (hA j) (hSup j)
    exact ⟨P l,hP l hl⟩
  have hGMem (l : List Space) (hl : l ≠ []) : MemLp (orderedDerivative l g) 2 μ := by
    have hlen : 0 < l.length := List.length_pos_iff.mpr hl
    have hCoords (J : Fin l.length → Fin 3) :
        MemLp (orderedDerivative ((List.ofFn J).map axis) g) 2 μ := by
      apply (orderedDerivative_conjugatingLogGradient_memLp_two a hR _ ?_ ?_).1
      · intro he
        have := congrArg List.length he
        simp only [List.length_map,List.length_ofFn,List.length_nil] at this
        omega
      · intro d hd
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
        simp [axis,PiLp.norm_single]
    have hTensor := (iteratedFDeriv_memLp_of_coordinateWord l.length hg hCoords).1
    let B₀ := ∏ k : Fin l.length, ‖l.get k‖
    have hBound (x : Space) : ‖orderedDerivative l g x‖ ≤ B₀*‖iteratedFDeriv ℝ l.length g x‖ := by
      have h := (iteratedFDeriv ℝ l.length g x).le_opNorm l.get
      rwa [iteratedFDeriv_apply_directionWord l.length l.get hg x,List.ofFn_get,mul_comm] at h
    have hSmooth := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hg.contDiffOn)
    exact (hTensor.norm.const_mul B₀).of_le hSmooth.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => (hBound x).trans (Real.le_norm_self _))
  have hHigh (j : Bool × Fin 3) (l : List Space) (hl : n+1-2 < l.length) (hm : l.length ≤ n+1) :
      ∃ P : Trace T (Lp (ℂ →L[ℝ] ℂ) 2 μ), ∀ t, ∀ᵐ x ∂μ,
        P t x = orderedDerivative l (A j t) x := by
    rcases j with ⟨s,j⟩
    cases s with
    | false =>
      have hne : l ≠ [] := by intro he; rw [he,List.length_nil] at hl; omega
      have hRep : D ∘ orderedDerivative l g = orderedDerivative l (D ∘ g) :=
        funext fun x => (orderedDerivative_map isOpen_univ l D hg.contDiffOn (mem_univ x)).symm
      have hMem := D.comp_memLp' (hGMem l hne)
      refine ⟨ContinuousMap.const I (hMem.toLp _),fun t => ?_⟩
      rw [hFixed,← hRep]
      exact hMem.coeFn_toLp
    | true =>
      refine ⟨(L.compLpL 2 μ).compLeftContinuous ℝ _ (C i j l),fun t => ?_⟩
      filter_upwards [L.coeFn_compLpL (C i j l t),hCRep i j t l hm] with x hp hx
      change (L.compLpL 2 μ (C i j l t)) x = orderedDerivative l (A (true,j) t) x
      rw [hp,hx]
      exact (orderedDerivative_map isOpen_univ l L (hF (true,j) t).contDiffOn (mem_univ x)).symm
  obtain ⟨G,hG,hRep,hG₀,X,W,hX,hXB,hW,hSum⟩ :=
    exists_finiteJacobiBesselValue_traceJets_slices hT hR₀ hv i n hn U hU h₀ hLow hHigh
  refine ⟨G,hG,hRep,hG₀,C i,X,W,hC i,hCRep i,hX,hXB,?_,hSum⟩
  intro j l hl t
  have hMap (l : List Space) (x : Space) :
      orderedDerivative l (A j t) x = L (orderedDerivative l (F j t) x) :=
    orderedDerivative_map isOpen_univ l L (hF j t).contDiffOn (mem_univ x)
  filter_upwards [hW j l hl t] with x hx
  change W j l t x = ((derivativePartitions l).map
    (fun p => orderedDerivative p.1 (A j t) x (X j p.2 t x))).sum at hx
  simpa only [hMap,F,L,toSpanSingleton_apply,smul_apply,id_apply] using hx

theorem exists_finiteJacobiBesselValue_traceJets_of_velocity {T a R : ℝ} (hT : 0 < T) (hR : 1 ≤ R)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space)))
    (i : Fin 3) (n : ℕ) (hn : 3 ≤ n)
    (V : List Space → Trace T (HilbertSpatialL2 Space))
    (hV : ∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => V l t))
    (hV₀ : ∀ t, ∀ᵐ x ∂μ, V [] t x = v (t,x))
    (U : Bool × Fin 3 → List Space → Trace T L²c)
    (hU : ∀ j t, HasSpatialWeakDerivativesTo n (fun l => U j l t))
    (h₀ : ∀ j, U j [] (leftEndpoint hT.le) = 0) :
    ∃ G : List Space → Trace T ScalarL2,
      (∀ t, HasSpatialWeakDerivativesTo (n+1) (fun l => G l t)) ∧
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂μ, G [] t x =
        ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x)*
          ((besselGradientL2 j.2 (U j [] t)) x).re) ∧
      G [] (leftEndpoint hT.le) = 0 ∧
      ∃ (C : Fin 3 → List Space → Trace T ScalarL2)
        (X W : (Bool × Fin 3) → List Space → Trace T L²c),
        (∀ j t, HasSpatialWeakDerivativesTo (n+1) (fun l => C j l t)) ∧
        (∀ j t (l : List Space), l.length ≤ n+1 →
          (C j l t : Space → ℝ) =ᵐ[μ] orderedDerivative l
            (fun x => jacobiBesselValueCoefficient a R v i (true,j) (t,x))) ∧
        (∀ j t, HasSpatialWeakDerivativesTo (n+1) (fun l => X j l t)) ∧
        (∀ j t k, k ≤ n+1 → spatialWordMaximum (fun l => X j l t) k ≤
          max ‖besselGradientL2 j.2‖ (∑ d : Fin 3, ‖besselHessianL2 d j.2‖)*
          spatialWordMaximum (fun l => U j l t) (min k n)) ∧
        (∀ j (l : List Space), l.length ≤ n+1 → ∀ (t : Icc (0:ℝ) T), ∀ᵐ x ∂μ, W j l t x =
          ((derivativePartitions l).map (fun p => orderedDerivative p.1
            (fun y => jacobiBesselValueCoefficient a R v i j (t,y)) x • X j p.2 t x)).sum) ∧
        ∀ l t, G l t = (Complex.reCLM.compLpL 2 μ) (∑ j,W j l t) := by
  have hVs (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x : Space => v (t,x)) :=
    contDiffOn_univ.mp (hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  exact exists_finiteJacobiBesselValue_traceJets_of_velocity_slices (a := a) hT hR hVs i n hn V hV hV₀ U hU h₀

end ChaplyginBlowup.Acoustic
