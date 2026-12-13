import ChaplyginBlowup.ClosedProfileAngularWordCalculus

/-! The inverse flow identifies the moving support of every mixed word.
On its complement the profile and all its within derivatives vanish,
also at the end faces of the time window. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Apply the angular derivatives before the ordered physical derivatives
in the mixed norms of Proposition 5.3. -/
def closedProfileAngleWord {I : Set ℝ} (t : I) (l : List SpaceTime) (j : ℕ)
    (F : SpaceTime × ℝ → E) (y : Space × ℝ) : E :=
  let S := I ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  orderedDerivativeWithin S l (fun z => orderedDerivativeWithin Ω
    (List.replicate j ((0,1):SpaceTime × ℝ)) F (z,y.2)) (t,y.1)

private theorem orderedDerivative_zero_off_labels {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {s : Set D} {K : Set Space} (hK : IsClosed K) (Y : D → Space) (hY : ContinuousOn Y s)
    {u : D → E} (off : ∀ z ∈ s, Y z ∉ K → u z = 0) (l : List D) :
    ∀ z ∈ s, Y z ∉ K → orderedDerivativeWithin s l u z = 0 := by
  induction l with
  | nil => exact off
  | cons d l ih =>
    intro z hz ho
    have near : ∀ᶠ q in 𝓝[s] z, Y q ∉ K := (hY z hz).eventually
      (hK.isOpen_compl.mem_nhds (show Y z ∈ Kᶜ from ho))
    have eq : orderedDerivativeWithin s l u =ᶠ[𝓝[s] z] fun _ => (0:E) := by
      filter_upwards [self_mem_nhdsWithin,near] with q hq hO
      exact ih q hq hO
    change fderivWithin ℝ _ s z d = 0
    rw [eq.fderivWithin_eq_of_mem hz,fderivWithin_const_apply]
    rfl

theorem closedProfileAngleWord_off_labels {I : Set ℝ} (t : I) {K : Set Space} (hK : IsClosed K)
    (Y : SpaceTime → Space) (F : SpaceTime × ℝ → E) :
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContinuousOn Y S → (∀ z ∈ Ω, Y z.1 ∉ K → F z=0) →
    ∀ (l : List SpaceTime) (j : ℕ) (y : Space × ℝ),
      Y (t,y.1) ∉ K → closedProfileAngleWord t l j F y = 0 := by
  intro S Ω cy off l j y outside
  have first : MapsTo (Prod.fst : SpaceTime × ℝ → SpaceTime) Ω S := fun _ h => h.1
  have ca : ContinuousOn (fun z : SpaceTime × ℝ => Y z.1) Ω := cy.comp continuous_fst.continuousOn first
  let ds := List.replicate j ((0,1):SpaceTime × ℝ)
  have zeroA := orderedDerivative_zero_off_labels hK (fun z : SpaceTime × ℝ => Y z.1) ca off ds
  have here : (t.val,y.1) ∈ S := ⟨t.property,mem_univ _⟩
  exact orderedDerivative_zero_off_labels hK Y cy
    (fun z (hz : z ∈ S) ho => zeroA (z,y.2) ⟨hz,mem_univ _⟩ ho) l (t.val,y.1) here outside

theorem closedProfileAngleWord_contDiff {I : Set ℝ} (hI : UniqueDiffOn ℝ I) (t : I)
    (l : List SpaceTime) (j : ℕ) {F : SpaceTime × ℝ → E} :
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ F Ω → ContDiff ℝ ∞ (closedProfileAngleWord t l j F) := by
  intro S Ω smooth
  have hs : UniqueDiffOn ℝ S := hI.prod uniqueDiffOn_univ
  have here (y : Space × ℝ) : (t.val,y.1) ∈ S := ⟨t.property,mem_univ _⟩
  let U := orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) F
  have su : ContDiffOn ℝ ∞ U Ω := orderedDerivativeWithin_contDiffOn (hs.prod uniqueDiffOn_univ) smooth _
  have sJ := orderedDerivativeWithin_contDiffOn (hs.prod uniqueDiffOn_univ) su (l.map fun e => (e,0))
  apply contDiffOn_univ.mp
  apply (sJ.comp (((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn)
    (fun (y : Space × ℝ) _ => ⟨here y,mem_univ y.2⟩)).congr
  intro y _
  exact Angle.parameterWord_slice hs su l y.2 (here y)

end ChaplyginBlowup.Acoustic
