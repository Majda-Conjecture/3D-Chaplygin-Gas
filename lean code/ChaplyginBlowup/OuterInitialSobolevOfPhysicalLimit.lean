import ChaplyginBlowup.OuterReferenceInitialRegularity

/-! Identify the global Sobolev initial data on the physical reference flow
used later for compact transfer, via the pointwise limits of the exact layers. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- The reference returned from the exact stages has full-space initial
regularity. Only its physical initial pointwise limits, its density range,
and the stage estimates are used to identify its initial trace. -/
theorem outer_initial_sobolev_of_physical_limit {z T : ℝ} (hz : 2 ≤ z)
    (u : ℕ → Flow) (S τ : ℕ → ℝ) (hτ : Monotone τ)
    (hu : ∀ n, SolvesOn (u n) (S n)) (hLive : ∀ j n, j ≤ n → τ j < S n)
    (hCover : ∀ t ∈ Ico 0 T, ∃ j, t < τ j)
    (q : ℕ → ℕ) (hq : Monotone q) (hqTop : Tendsto q atTop atTop)
    (V : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 Space))
    (C : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 ℝ))
    (hV : ∀ n t, HasSpatialWeakDerivativesTo (q n) (fun l => V n l t))
    (hC : ∀ n t, HasSpatialWeakDerivativesTo (q n) (fun l => C n l t))
    (hV₀ : ∀ n t, (V n [] t : Space → Space) =ᵐ[volume]
      fun x => (u (n+1)).v t x-(u n).v t x)
    (hC₀ : ∀ n t, (C n [] t : Space → ℝ) =ᵐ[volume]
      fun x => ((u (n+1)).ρ t x)⁻¹-((u n).ρ t x)⁻¹)
    (hStep : ∀ n, ‖spatialSobolevTraceSize (V n) (q n)+spatialSobolevTraceSize (C n) (q n)‖ ≤
      (outerLayerFrequency z n)⁻¹)
    (hT : 0 < T) (hτ₀ : ∀ n, 0 ≤ τ n)
    (hStage : ∀ n (w : List (Fin 3)),
      MemLp (orderedDerivative (w.map axis) ((u n).v 0)) 2 (volume : Measure Space) ∧
      MemLp (orderedDerivative (w.map axis) (fun x => ((u n).ρ 0 x)⁻¹-1)) 2 (volume : Measure Space))
    (w : Flow) (hw : SolvesOn w T) (hEnd : EndpointState w T)
    (hPhysical : ∀ x, Tendsto (fun n => (u n).v 0 x) atTop (𝓝 (w.v 0 x)) ∧
      Tendsto (fun n => (u n).ρ 0 x) atTop (𝓝 (w.ρ 0 x))) :
    (∀ m, MemLp (iteratedFDeriv ℝ m w.trace.v) 2 (volume : Measure Space) ∧
      MemLp (iteratedFDeriv ℝ m (fun x => w.trace.ρ x-1)) 2 (volume : Measure Space)) ∧
    ∀ (l : List (Fin 3)) x, Tendsto (fun n => orderedDerivative (l.map axis) ((u n).v 0) x)
      atTop (𝓝 (orderedDerivative (l.map axis) w.trace.v x)) ∧
      Tendsto (fun n => orderedDerivative (l.map axis) (fun y => ((u n).ρ 0 y)⁻¹-1) x)
        atTop (𝓝 (orderedDerivative (l.map axis) (fun y => (w.trace.ρ y)⁻¹-1) x)) := by
  obtain ⟨Z,_,_,hs,hd,hJ,_⟩ := exists_outer_reference_sound_limit hz u S τ hτ hu hLive hCover
    q hq hqTop V C hV hC hV₀ hC₀ hStep
  have hJet (l : List (Fin 3)) (x : Space) : Tendsto (fun n =>
      orderedDerivative (l.map axis) (fun y => flowSoundField (u n) (0,y)) x) atTop (𝓝 (Z l (0,x))) :=
    (hJ l 0).tendsto_at (x := (0,x)) ⟨⟨le_rfl,hτ₀ 0⟩,mem_univ _⟩
  have hZero : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have hSame (x : Space) : (Z [] (0,x)).snd = w.v 0 x ∧ 1+(Z [] (0,x)).fst = (w.ρ 0 x)⁻¹ := by
    have hf : Tendsto (fun n => flowSoundField (u n) (0,x)) atTop (𝓝 (Z [] (0,x))) := hJet [] x
    have h₁ := ((WithLp.sndL 2 ℝ ℝ Space).continuous.tendsto _).comp hf
    have h₂ := ((WithLp.fstL 2 ℝ ℝ Space).continuous.tendsto _).comp hf
    have hSpeed : Tendsto (fun n => 1+(flowSoundField (u n) (0,x)).fst) atTop
        (𝓝 (1+(Z [] (0,x)).fst)) := tendsto_const_nhds.add h₂
    simp only [flowSoundField_fst] at hSpeed
    exact ⟨tendsto_nhds_unique h₁ (hPhysical x).1,
      tendsto_nhds_unique hSpeed ((hPhysical x).2.inv₀ (hw.positiveRho 0 hZero x).ne')⟩
  obtain ⟨v,p,hRep,hRange⟩ := hEnd
  let t₀ := leftEndpoint hT.le
  have hLow (x : Space) : (1/2:ℝ) ≤ 1+(Z [] (0,x)).fst := by
    rw [(hSame x).2]
    have h := (hRange t₀ x).2.2
    rw [(hRep t₀ hT x).2,sub_add_cancel] at h
    rw [le_inv_comm₀ (by norm_num : (0:ℝ) < 1/2) (hw.positiveRho 0 hZero x)]
    change w.ρ 0 x ≤ (1/2:ℝ)⁻¹
    norm_num
    exact h.trans (by norm_num)
  have hData : (outerReferenceFlow (Z [])).trace = w.trace := by
    exact congrArg₂ Data.mk (funext fun x => (hSame x).1) (funext fun x => by
      change (1+(Z [] (0,x)).fst)⁻¹ = w.ρ 0 x
      rw [(hSame x).2,inv_inv])
  obtain ⟨hReg,_⟩ := outerReference_initial_sobolev_and_cutoff hz hT u S hu τ hτ₀ q hq hqTop
    Z (hs []) hd hJet (by norm_num : (0:ℝ) < 1/2) hLow V C
    (fun n => hV n _) (fun n => hC n _) (fun n => hV₀ n _) (fun n => hC₀ n _) hStep hStage
  rw [hData] at hReg
  refine ⟨hReg,?_⟩
  let f (n : ℕ) (x : Space) := flowSoundField (u n) (0,x)
  let g (x : Space) := Z [] (0,x)
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) :=
    (flowSoundField_contDiffOn (hu n)).comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ⟨⟨le_rfl,(hu n).positiveTime⟩,trivial⟩)
  have hg : ContDiff ℝ ∞ g := (hs []).comp_contDiff (contDiff_const.prodMk contDiff_id)
    (fun _ => ⟨hZero,trivial⟩)
  intro l x
  have hComp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : AcousticFibre →L[ℝ] E) :
      Tendsto (fun n => orderedDerivative (l.map axis) (P ∘ f n) x) atTop
        (𝓝 (orderedDerivative (l.map axis) (P ∘ g) x)) := by
    rw [orderedDerivative_map isOpen_univ _ P hg.contDiffOn (mem_univ x)]
    change Tendsto _ atTop (𝓝 (P (orderedDerivative (l.map axis) (fun y => Z [] (0,y)) x)))
    rw [congrFun (outer_sound_spatial_word hZero Z hd l) x]
    apply ((P.continuous.tendsto _).comp (hJet l x)).congr'
    exact Eventually.of_forall fun n => (orderedDerivative_map isOpen_univ _ P (hf n).contDiffOn (mem_univ x)).symm
  let Q := WithLp.sndL 2 ℝ ℝ Space
  let P := WithLp.fstL 2 ℝ ℝ Space
  have hvEq : Q ∘ g = w.trace.v := funext fun y => (hSame y).1
  have hcEq : P ∘ g = fun y => (w.trace.ρ y)⁻¹-1 := by
    funext y
    change (Z [] (0,y)).fst = (w.ρ 0 y)⁻¹-1
    linarith only [(hSame y).2]
  have hVlim := hComp Q
  have hClim := hComp P
  rw [hvEq] at hVlim
  rw [hcEq] at hClim
  exact ⟨hVlim,hClim⟩

end ChaplyginBlowup.Acoustic
