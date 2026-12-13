import ChaplyginBlowup.LongitudinalMixedWordOnLabelSupport
import ChaplyginBlowup.SoundProfileAngleFirstAmplitudeBounds
import ChaplyginBlowup.SoundProfileSpatialProductMixedWeight

/-! Read every subword needed by the actual Leibniz estimate from the
physical arrays of the same profile. Subwords never increase either
the time order or the space order of the chosen word. -/

noncomputable section

open Set Function MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

theorem closedProfileAngleWord_map {T : ℝ} (hT : 0 < T)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {u : SpaceTime × ℝ → E}
    (hu : ContDiffOn ℝ ∞ u ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)))
    (t : Icc (0:ℝ) T) (l : List SpaceTime) (j : ℕ) :
    closedProfileAngleWord t l j (L ∘ u) = L ∘ closedProfileAngleWord t l j u := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  let a := List.replicate j ((0,1):SpaceTime × ℝ)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hΩ : UniqueDiffOn ℝ Ω := hS.prod uniqueDiffOn_univ
  funext y
  let t₀ : SpaceTime := (t,y.1)
  have ht₀ : t₀ ∈ S := ⟨t.property,mem_univ _⟩
  let v (z : SpaceTime) := orderedDerivativeWithin Ω a u (z,y.2)
  have hv : ContDiffOn ℝ ∞ v S :=
    (orderedDerivativeWithin_contDiffOn hΩ hu a).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hz => ⟨hz,mem_univ _⟩)
  change orderedDerivativeWithin S l (fun z => orderedDerivativeWithin Ω a (L ∘ u) (z,y.2)) t₀ =
    L (orderedDerivativeWithin S l v t₀)
  refine (orderedDerivativeWithin_congr_eqOn (v := L ∘ v) (fun z hz => ?_) l ht₀).trans
    (orderedDerivativeWithin_map hS hv L l ht₀)
  exact orderedDerivativeWithin_map hΩ hu L a ⟨hz,mem_univ _⟩

set_option maxHeartbeats 11000000 in
theorem closedProfileAcoustic_subword_bounds_of_arrays {T a R A s amp H₂ H₀ : ℝ} (hT : 0 < T)
    (hamp : 0 < amp) (U : SoundProfile) (t : Icc (0:ℝ) T) (m k j : ℕ) (l : Fin m → Fin 3) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let ν := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi)))
    let dirs := ((List.ofFn (axis ∘ l)).map fun d => (0,d))++List.replicate k ((1,0):SpaceTime)
    let C := ‖soundFibreEquiv.symm.toContinuousLinearMap‖
    ContDiffOn ℝ ∞ U Ω → (∀ z ∈ S, Periodic (fun θ => U (z,θ)) (2*Real.pi)) →
    (∀ k' ≤ k, ∀ m' ≤ m,
      let J := profileSlabTimeWordJet transverseLabelAngleAxis amp⁻¹ (profileSoundFibre U) k' t (m'+j)
      MemLp J 2 (profileCylinderMeasure a R) ∧ lpNorm J 2 (profileCylinderMeasure a R) ≤ H₂*weight (m'+k'+j) A s ∧
      MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ H₀*weight (m'+k'+j) A s) →
    ∀ v : List SpaceTime, v.Sublist dirs → let J := closedProfileAngleWord t v j U
      (∀ y, ‖J y‖ ≤ amp*((C*H₀)*weight (v.length+j) A s)) ∧
      eLpNorm (fun y : Space × ℝ => conjugatingWeight a R y.1 • J y) 2 ν ≤
        ENNReal.ofReal (amp*((C*H₂)*weight (v.length+j) A s)) := by
  intro S Ω ν dirs C hU hPer hArrays v hv J
  have hDirs : dirs = (List.ofFn l).map (fun q : Fin 3 => ((0,axis q):SpaceTime)) ++
      List.replicate k ((1,0):SpaceTime) := by
    simp only [dirs,List.map_ofFn]
    rfl
  rw [hDirs] at hv
  obtain ⟨left,right,hSplit,hLeft,hRight⟩ := List.sublist_append_iff.mp hv
  obtain ⟨u,hu,hL⟩ := List.sublist_map_iff.mp hLeft
  obtain ⟨k',hk',hR⟩ := List.sublist_replicate_iff.mp hRight
  have hm' : u.length ≤ m := hu.length_le.trans_eq (List.length_ofFn (f := l))
  have hv' : v = ((List.ofFn (axis ∘ u.get)).map fun d => (0,d))++List.replicate k' ((1,0):SpaceTime) := by
    rw [hSplit,hL,hR,List.map_ofFn]
    have hm := congrArg (List.map (fun q : Fin 3 => ((0,axis q):SpaceTime))) (List.ofFn_get u)
    rw [List.map_ofFn] at hm
    rw [← hm]
    rfl
  have hLength : v.length = u.length+k' := by
    rw [hSplit,hL,hR,List.length_append,List.length_map,List.length_replicate]
  let F := soundFibreEquiv.toContinuousLinearMap ∘ U
  let L := soundFibreEquiv.symm.toContinuousLinearMap
  have hF : ContDiffOn ℝ ∞ F Ω := soundFibreEquiv.contDiff.comp_contDiffOn hU
  have hP (z : SpaceTime) (hz : z ∈ S) : Periodic (fun θ => F (z,θ)) (2*Real.pi) :=
    fun θ => congrArg soundFibreEquiv (hPer z hz θ)
  obtain ⟨h₂,h₂cap,h₀,h₀cap⟩ := hArrays k' hk' u.length hm'
  obtain ⟨hp,_,hn⟩ := closedProfile_angleFirstWord_le_amplitude_mul hT F t u.length k' j u.get hamp
    (H₂*weight (u.length+k'+j) A s) (H₀*weight (u.length+k'+j) A s) hF hP h₂ h₂cap h₀ h₀cap
  let JF := closedProfileAngleWord t v j F
  have hp' : ∀ y, ‖JF y‖ ≤ amp*(H₀*weight (v.length+j) A s) := by
    rw [hLength]
    simpa only [JF,hv',closedProfileAngleWord] using hp
  have hn' : eLpNorm (fun y => conjugatingWeight a R y.1 • JF y) 2 ν ≤
      ENNReal.ofReal (amp*(H₂*weight (v.length+j) A s)) := by
    rw [hLength]
    simpa only [JF,hv',closedProfileAngleWord] using hn
  have hEq : J = L ∘ JF := by
    have hId : L ∘ F = U := funext fun z => soundFibreEquiv.symm_apply_apply (U z)
    have h := closedProfileAngleWord_map hT L hF t v j
    rw [hId] at h
    exact h
  rw [hEq]
  refine ⟨fun y => (L.le_opNorm (JF y)).trans ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (hp' y) (norm_nonneg L)).trans_eq (by dsimp only [C,L]; ring)
  · have hq : ∀ᵐ y ∂ν, ‖conjugatingWeight a R y.1 • (L ∘ JF) y‖ ≤
        ‖L‖*‖conjugatingWeight a R y.1 • JF y‖ :=
      Filter.Eventually.of_forall (fun y => by
        change ‖conjugatingWeight a R y.1 • L (JF y)‖ ≤ _
        rw [← map_smul]
        exact L.le_opNorm _)
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hq 2).trans ?_
    exact (mul_le_mul_right hn' _).trans_eq (by rw [← ENNReal.ofReal_mul (norm_nonneg L)]; congr 1; dsimp only [C,L]; ring)

end ChaplyginBlowup.Acoustic
