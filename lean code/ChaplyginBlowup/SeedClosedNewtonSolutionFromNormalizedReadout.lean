import ChaplyginBlowup.SeedClosedNewtonSolution

/-! The Newton error jets are read from the correction of the same
closed physical solution in sound and velocity coordinates. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic Sobolev TimeSobolev

set_option maxRecDepth 8000 in
theorem ClosedSeedNewtonSolution.of_normalized_physical_readout
    {T a R err : ℝ} {q : ℕ} {Z₀ : SpaceTime → SoundState} {f : Flow} (hT : 0 < T)
    (u : Icc (0:ℝ) T → Space → AcousticFibre)
    (Y : Fin 3 → List Space → Trace T EnergySpace)
    (ζ : Fin 3 → ℝ → Space → AcousticFibre)
    (flow : f = ⟨fun t x => (u (projIcc 0 T hT.le t) x).snd,
      fun t x => ((u (projIcc 0 T hT.le t) x).fst+1)⁻¹⟩)
    (hSol : SolvesOn f T)
    (hInit : ∀ x, f.ρ 0 x = ((Z₀ (0,x)).snd)⁻¹)
    (hParity : ∀ (t : Icc (0:ℝ) T) x, f.ρ t (-x) = f.ρ t x ∧ f.v t (-x) = -f.v t x)
    (hRange : ∀ (t : Icc (0:ℝ) T) x, (1/2:ℝ) ≤ (u t x).fst+1 ∧ (u t x).fst+1 ≤ 2 ∧
      ‖(u t x).snd‖ ≤ (1/2:ℝ)*((u t x).fst+1))
    (hSmooth : ContDiffOn ℝ ∞ (fun y : SpaceTime => u (projIcc 0 T hT.le y.1) y.2)
        (Icc 0 T ×ˢ (univ : Set Space)))
    (hTime : ∀ (i : Fin 2) t x, HasDerivAt (fun s => ζ i.castSucc s x) (ζ i.succ t x) t)
    (hDiff : ∀ (t : Icc (0:ℝ) T) x, ζ 0 t x = u t x-(soundFibreEquiv (Z₀ (t,x))-soundRest))
    (hRep : ∀ i (t : Icc (0:ℝ) T), (Y i [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • ζ i t x)
    (hWeak : ∀ i k t, HasSpatialWeakDerivativesTo k (fun l => Y i l t))
    (hL2 : ∀ i, Real.sqrt ((2*Real.pi)^3)*‖spatialSobolevTraceSize (Y i) q‖ ≤ err)
    (hPoint : ∀ i (l : List (Fin 3)), l.length ≤ q → ∀ (t : Icc (0:ℝ) T) x,
      conjugatingWeight a R x*‖orderedDerivative (l.map axis) (ζ i t) x‖ ≤ err)
    (hDecay : ∃ M : ℝ, ∀ (t : Icc (0:ℝ) T) x,
      conjugatingWeight a R x*(‖f.v t x‖+‖(f.ρ t x)⁻¹-1‖) ≤ M)
    (hSob : ∀ (t : Icc (0:ℝ) T) (l : List (Fin 3)),
      MemLp (orderedDerivative (l.map axis) (f.v t)) 2 volume ∧
      MemLp (orderedDerivative (l.map axis) (fun x => (f.ρ t x)⁻¹-1)) 2 volume) :
    ∃ correction : ClosedSeedNewtonSolution Z₀ T a R err q, correction.flow = f := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  have read (t : I) (x : Space) :
      f.v t x = (u t x).snd ∧ (f.ρ t x)⁻¹ = (u t x).fst+1 := by
    rw [flow]
    change (u (projIcc 0 T hT.le (t:ℝ)) x).snd = (u t x).snd ∧
      ((u (projIcc 0 T hT.le (t:ℝ)) x).fst+1)⁻¹⁻¹ = (u t x).fst+1
    rw [projIcc_of_mem hT.le t.property,inv_inv]
    exact ⟨rfl,rfl⟩
  have smooth : ContDiffOn ℝ ∞ (fun w : SpaceTime => (f.v w.1 w.2,(f.ρ w.1 w.2)⁻¹)) S := by
    have hv := (WithLp.sndL 2 ℝ ℝ Space).contDiff.comp_contDiffOn hSmooth
    have hc := ((WithLp.fstL 2 ℝ ℝ Space).contDiff.comp_contDiffOn hSmooth).add
      (contDiffOn_const (c := (1:ℝ)))
    refine (hv.prodMk hc).congr (fun w _ => ?_)
    rw [flow]
    exact Prod.ext rfl (inv_inv _)
  have error (t : I) (x : Space) :
      ζ 0 t x = soundFibreEquiv ((f.v t x,(f.ρ t x)⁻¹)-Z₀ (t,x)) := by
    rw [hDiff t x,map_sub,(read t x).1,(read t x).2]
    have actual : soundFibreEquiv ((u t x).snd,(u t x).fst+1) = u t x+soundRest := by
      apply (WithLp.equiv 2 (ℝ × Space)).injective
      change ((u t x).fst+1,(u t x).snd) = ((u t x).fst+1,(u t x).snd+0)
      rw [add_zero]
    rw [actual]
    change u t x-(soundFibreEquiv (Z₀ (t,x))-soundRest) = u t x+soundRest-soundFibreEquiv (Z₀ (t,x))
    abel
  have subsonic (t : I) (x : Space) :
      (1:ℝ)/2 ≤ (f.ρ t x)⁻¹ ∧ (f.ρ t x)⁻¹ ≤ 2 ∧ ‖f.v t x‖ ≤ (1/2:ℝ)*(f.ρ t x)⁻¹ := by
    rw [(read t x).1,(read t x).2]
    exact hRange t x
  let correction : ClosedSeedNewtonSolution Z₀ T a R err q := {
    flow := f
    solves := hSol
    closedSmooth := smooth
    initialDensity := hInit
    reflection := hParity
    subsonic := subsonic
    jet := ζ
    weightedJet := Y
    physicalError := error
    timeDerivative := hTime
    representative := hRep
    weakDerivatives := hWeak
    weightedL2 := hL2
    weightedPointwise := hPoint
    spatialDecay := hDecay
    spatialSobolev := hSob }
  exact ⟨correction,rfl⟩

end ChaplyginBlowup.Seed
