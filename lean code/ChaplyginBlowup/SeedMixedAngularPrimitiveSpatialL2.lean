import ChaplyginBlowup.SeedAngularPrimitiveSpatialL2
import ChaplyginBlowup.ProfileAngularMixedJets

/-! The angular primitive estimate for each actual mixed spatial-angular
derivative. The compact carrier supplies representatives and incurs no factor
depending on its radius in the final spatial L² norm. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace ChaplyginBlowup.Seed
open Angle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem lpNorm_mixedPhaseJet_normalizedPrimitive {K : Set Space} (hK : IsCompact K)
    {p B : ℝ} (hp : 0 < p) {F : Space × ℝ → E} (hF : ContDiff ℝ ∞ F)
    (hOff : ∀ x ∉ K, ∀ θ, F (x,θ) = 0)
    (hPer : ∀ x, Function.Periodic (fun θ => F (x,θ)) p)
    (hMean : ∀ x, averageOf p (fun θ => F (x,θ)) = 0) (m j : ℕ)
    (hSize : ∀ θ, lpNorm (fun x => mixedPhaseJet F m j x θ) 2 volume ≤ B) (θ : ℝ) :
    let G (x : Space) := mixedPhaseJet (fun w => normalizedPrimitive p (fun s => F (w.1,s)) w.2) m j x θ
    MemLp G 2 volume ∧ lpNorm G 2 volume ≤ 2*p*B := by
  intro G
  let H (w : Space × ℝ) := mixedPhaseJet F m j w.1 w.2
  obtain ⟨hH,hComm⟩ := mixedPhaseJet_primitive_eq hp hF hPer hMean m j
  have hOffH (x : Space) (hx : x ∉ K) (s : ℝ) : H (x,s) = 0 := by
    have he : (fun y => iteratedDeriv j (fun t => F (y,t)) s) =ᶠ[𝓝 x] (fun _ : Space => (0:E)) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [show (fun t => F (y,t)) = (fun _ : ℝ => (0:E)) from funext (hOff y hy)]
      simp
    change iteratedFDeriv ℝ m _ x = 0
    rw [(he.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
    simp
  have h := lpNorm_normalizedPrimitive_spatial hK hp (F := H) hH hOffH
    (fun x => (hComm x).1) (fun x => (hComm x).2.1) hSize θ
  have he : G = fun x => normalizedPrimitive p (fun s => H (x,s)) θ :=
    funext (fun x => (hComm x).2.2 θ)
  rwa [he]

end ChaplyginBlowup.Seed
