import ChaplyginBlowup.SeedClosedNewtonSolution
import ChaplyginBlowup.CoordinateDerivativeTensors

/-! Read the sound difference of the same closed solution from its weighted
ordered words, including the two derivatives needed by the curvature margin. -/
noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

theorem ClosedSeedNewtonSolution.physical_sound_error_tensors
    {T aw R err : ℝ} {q : ℕ} {U : SpaceTime → SoundState}
    (seed : ClosedSeedNewtonSolution U T aw R err q)
    (ha : 0 ≤ aw) (sm : ContDiffOn ℝ ∞ U (Icc 0 T ×ˢ (univ : Set Space)))
    (t : Icc (0:ℝ) T) :
    let d (x : Space) := (seed.flow.ρ t x)⁻¹-(U (t,x)).snd
    ContDiff ℝ ∞ d ∧ ∀ n ≤ q, ∀ x, ‖iteratedFDeriv ℝ n d x‖ ≤ (3:ℝ)^n*err := by
  intro d
  let Uₜ (x : Space) := U (t,x)
  let Zₜ (x : Space) : SoundState := (seed.flow.v t x,(seed.flow.ρ t x)⁻¹)
  have slice (F : SpaceTime → SoundState) (hs : ContDiffOn ℝ ∞ F (Icc 0 T ×ˢ (univ : Set Space))) :
      ContDiff ℝ ∞ (fun x : Space => F (t,x)) :=
    contDiffOn_univ.mp (hs.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨t.property,mem_univ y⟩))
  have su : ContDiff ℝ ∞ Uₜ := slice U sm
  have sz : ContDiff ℝ ∞ Zₜ := slice _ seed.closedSmooth
  have sd : ContDiff ℝ ∞ d := sz.snd.sub su.snd
  let V := seed.jet 0 t
  have rep : V = fun x => soundFibreEquiv (Zₜ x-Uₜ x) := funext (seed.physicalError t)
  have sv : ContDiff ℝ ∞ V := by
    rw [rep]
    exact soundFibreEquiv.contDiff.comp (sz.sub su)
  let pr := WithLp.fstL 2 ℝ ℝ Space
  have eq : d = pr ∘ V := by
    funext x
    dsimp only [Function.comp_apply]
    rw [rep]
    rfl
  refine ⟨sd,?_⟩
  intro n hn x
  have chi : 1 ≤ conjugatingWeight aw R x :=
    Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
  have word (l : List (Fin 3)) (hl : l.length ≤ q) : ‖orderedDerivative (l.map axis) d x‖ ≤ err := by
    rw [eq,orderedDerivative_map isOpen_univ _ pr sv.contDiffOn (mem_univ x),Function.comp_apply]
    have h := seed.weightedPointwise 0 l hl t x
    exact (WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) _).trans
      ((le_mul_of_one_le_left (norm_nonneg _) chi).trans h)
  apply (norm_iteratedFDeriv_le_sum_coordinateWord n sd x).trans
  calc
    _ ≤ ∑ _w : Fin n → Fin 3, err := Finset.sum_le_sum (fun w _ => word (List.ofFn w)
      (by simpa only [List.length_ofFn] using hn))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat]

end ChaplyginBlowup.Seed
