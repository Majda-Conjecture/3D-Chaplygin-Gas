import ChaplyginBlowup.SoundProfilePhaseCoefficientMixedWeight

/-! The full original finite source, including the modulation by the
first profile, in one physical cylinder norm. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

private theorem profileSlabTimeWordJet_add {T : ℝ} (hT : 0 < T)
    {f g : ℝ × (Space × ℝ) → AcousticFibre}
    (hf : ContDiffOn ℝ ∞ f (Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))))
    (hg : ContDiffOn ℝ ∞ g (Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))))
    (t : Icc (0:ℝ) T) (m k : ℕ) (q : ℝ) :
    profileSlabTimeWordJet transverseLabelAngleAxis q (fun z => f z + g z) k t m =
      profileSlabTimeWordJet transverseLabelAngleAxis q f k t m +
      profileSlabTimeWordJet transverseLabelAngleAxis q g k t m := by
  have he : profileSlabTimeSlice T (fun z => f z + g z) k t =
      fun x => profileSlabTimeSlice T f k t x + profileSlabTimeSlice T g k t x := by
    funext x
    let I := Icc (0:ℝ) T
    have hPath : ContDiff ℝ ∞ (fun s : ℝ => (s,x)) := contDiff_id.prodMk contDiff_const
    have hMap : MapsTo (fun s : ℝ => (s,x)) I (I ×ˢ (univ : Set (Space × ℝ))) :=
      fun _ hs => ⟨hs,mem_univ x⟩
    exact iteratedDerivWithin_fun_add t.property (uniqueDiffOn_Icc hT)
      (contDiffOn_infty.mp (hf.comp hPath.contDiffOn hMap) k t t.property)
      (contDiffOn_infty.mp (hg.comp hPath.contDiffOn hMap) k t t.property)
  funext x
  let d := transverseLabelAngleAxis
  let F := profileSlabTimeSlice T f k t
  let G := profileSlabTimeSlice T g k t
  have hArray : orderedWordJet d (fun y => F y + G y) x m =
      orderedWordJet d F x m + orderedWordJet d G x m := by
    apply PiLp.ext
    intro w
    exact orderedDerivative_add isOpen_univ (List.ofFn (d ∘ w))
      (profileSlabTimeSlice_contDiff hT hf k t).contDiffOn
      (profileSlabTimeSlice_contDiff hT hg k t).contDiffOn (mem_univ x)
  change q • orderedWordJet d (profileSlabTimeSlice T (fun z => f z + g z) k t) x m =
    q • orderedWordJet d F x m + q • orderedWordJet d G x m
  rw [he,hArray,smul_add]

set_option maxHeartbeats 5000000 in
/-- The original slow sum, fast sum and first modulation have a single
total-order bound. The phase itself is taken at order zero offset. -/
theorem meanProfileIntegrandWithin_mixedWord_le_of_profiles
    {T : ℝ} (hT : 0 < T) {ν : Measure (Space × ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {n : ℕ} (hn : 1 ≤ n) (b : SpaceTime → Space) (V : ℕ → SoundProfile)
    (t : Icc (0:ℝ) T) (m k o₁ o₂ : ℕ) (q : ℝ)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (B : ℕ → ℝ) (C H : ℕ → ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let P := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let I := Finset.Icc 1 n
    let d := transverseLabelAngleAxis
    ContDiffOn ℝ ∞ b S → (∀ i ∈ I, ContDiffOn ℝ ∞ (V i) Ω) →
    (∀ j ≤ k, 0 ≤ B j) → (∀ i ∈ I, ∀ j ≤ k, 0 ≤ C i j ∧ 0 ≤ H i j) →
    (∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseDirection b) j t) x l‖ ≤
        B j * weight (l+j) a r) →
    (∀ i ∈ I, ∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (V i)) j t) x l‖ ≤
        C i j * weight (l+j+o₁) a r) →
    (∀ i ∈ I, ∀ j ≤ k, ∀ l ≤ m+1,
      let J := profileSlabTimeWordJet d q (profileSoundFibre (V i)) j t l
      MemLp J p ν ∧ lpNorm J p ν ≤ H i j * weight (l+j+o₂) a r) →
    let D (M : ℝ) (i j : ℕ) := ∑ h ∈ range (j+1), 3 * (M * B h) * C i (j-h)
    let slowCost := ∑ ij ∈ profileLevelPairs 1 (n-1) n, 18 * ∑ j ∈ range (k+1), C ij.1 j * H ij.2 (k-j)
    let angularCost (M : ℝ) (i l : ℕ) := ∑ j ∈ range (k+1), 3 * D M i j * H l (k-j)
    let fastCost := ∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), angularCost 2 ij.1 ij.2
    let Z := profileSoundFibre (meanProfileIntegrandWithin S n b V)
    let J := profileSlabTimeWordJet d q Z k t m
    ContDiffOn ℝ ∞ Z P ∧ MemLp J p ν ∧ lpNorm J p ν ≤
      (slowCost + fastCost + angularCost 1 n 1) * weight (m+k+o₁+o₂+1) a r := by
  intro S Ω P I d hb hV hB hCH hPhase hCJet hHJet D slowCost angularCost fastCost Z J
  let W := weight (m+k+o₁+o₂+1) a r
  let A := profileSoundFibre (closedProfileKnownSlow T n V)
  let pairs := profileLevelPairs 2 (n-1) (n+1)
  let F (ij : ℕ × ℕ) := profileSoundFibre (closedProfileFastProduct T b (V ij.1) (V ij.2))
  let G := profileSoundFibre (closedProfileVelocityModulation T b (V n) (V 1))
  let Fsum (z : ℝ × (Space × ℝ)) := ∑ ij ∈ pairs, F ij z
  let jets (U : ℝ × (Space × ℝ) → AcousticFibre) := profileSlabTimeWordJet d q U k t m
  have hLower (i : ℕ) (hi : i ∈ Finset.Icc 1 (n-1)) : i ∈ I := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨h₁,h₂.trans (Nat.sub_le _ _)⟩
  have hSlow : ContDiffOn ℝ ∞ A P ∧ MemLp (jets A) p ν ∧ lpNorm (jets A) p ν ≤ slowCost*W :=
    closedProfileKnownSlow_mixedWord_le_totalWeight hT hp n V t m k o₁ o₂ q ha hr C H
      (fun i hi => hV i (hLower i hi)) (fun i hi => hCH i (hLower i hi))
      (fun i hi => hCJet i (hLower i hi)) (fun i hi => hHJet i (hLower i hi))
  have hAngular (i l : ℕ) (hi : i ∈ I) (hl : l ∈ I) :=
    closedProfilePhaseProducts_mixedWord_le_of_profiles hT hp b (V i) (V l) t m k 0 o₁ o₂ q ha hr B (C i) (H l)
      hb (hV i hi) (hV l hl) hB (fun j hj => (hCH i hi j hj).1) (fun j hj => (hCH l hl j hj).2)
      (fun j hj o ho x => by simpa only [Nat.add_zero] using hPhase j hj o ho x)
      (hCJet i hi) (hHJet l hl)
  have hFast (ij : ℕ × ℕ) (hij : ij ∈ pairs) :
      ContDiffOn ℝ ∞ (F ij) P ∧ MemLp (jets (F ij)) p ν ∧
        lpNorm (jets (F ij)) p ν ≤ angularCost 2 ij.1 ij.2 * W := by
    obtain ⟨hi,hl⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hij).1
    have hi' := Finset.mem_Icc.mp hi
    have hl' := Finset.mem_Icc.mp hl
    have ha' : ij.1 ∈ I := Finset.mem_Icc.mpr ⟨by omega,hi'.2.trans (Nat.sub_le _ _)⟩
    have hb' : ij.2 ∈ I := Finset.mem_Icc.mpr ⟨by omega,hl'.2.trans (Nat.sub_le _ _)⟩
    simpa only [Nat.zero_add] using (hAngular ij.1 ij.2 ha' hb').1
  have hMod : ContDiffOn ℝ ∞ G P ∧ MemLp (jets G) p ν ∧
      lpNorm (jets G) p ν ≤ angularCost 1 n 1 * W := by
    have hi : n ∈ I := Finset.mem_Icc.mpr ⟨hn,le_rfl⟩
    have hl : 1 ∈ I := Finset.mem_Icc.mpr ⟨le_rfl,hn⟩
    simpa only [Nat.zero_add] using (hAngular n 1 hi hl).2
  have hFsum : ContDiffOn ℝ ∞ Fsum P := ContDiffOn.sum (fun ij hij => (hFast ij hij).1)
  have hFastJet : MemLp (jets Fsum) p ν ∧ lpNorm (jets Fsum) p ν ≤ fastCost * W := by
    change MemLp (profileSlabTimeWordJet d q (fun z => ∑ ij ∈ pairs, F ij z) k t m) p ν ∧
      lpNorm (profileSlabTimeWordJet d q (fun z => ∑ ij ∈ pairs, F ij z) k t m) p ν ≤ _
    rw [profileSlabTimeWordJet_fun_sum hT pairs d q F (fun ij hij => (hFast ij hij).1) k t m]
    have hMem (ij : ℕ × ℕ) (hij : ij ∈ pairs) := (hFast ij hij).2.1
    exact ⟨memLp_finsetSum' _ hMem,
      (lpNorm_sum_le hMem hp).trans ((sum_le_sum fun ij hij => (hFast ij hij).2.2).trans_eq
        (sum_mul pairs (fun ij => angularCost 2 ij.1 ij.2) W).symm)⟩
  have hRead : Z = fun z => (A z + Fsum z) + G z := by
    funext z
    let w : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
    change soundFibreEquiv (meanProfileIntegrandWithin S n b V w) =
      (soundFibreEquiv (closedProfileKnownSlow T n V w) +
        ∑ ij ∈ pairs, soundFibreEquiv (closedProfileFastProduct T b (V ij.1) (V ij.2) w)) +
        soundFibreEquiv (closedProfileVelocityModulation T b (V n) (V 1) w)
    rw [meanProfileIntegrandWithin_eq_closedPhaseProducts,map_add,map_add,map_sum]
  have hReg : ContDiffOn ℝ ∞ Z P := by
    rw [hRead]
    exact (hSlow.1.add hFsum).add hMod.1
  have hArray : J = (jets A + jets Fsum) + jets G := by
    change profileSlabTimeWordJet d q Z k t m = _
    rw [hRead,profileSlabTimeWordJet_add hT (hSlow.1.add hFsum) hMod.1 t m k q,
      profileSlabTimeWordJet_add hT hSlow.1 hFsum t m k q]
  refine ⟨hReg,?_⟩
  rw [hArray]
  have hS := hSlow.2.1
  have hSF := hS.add hFastJet.1
  refine ⟨hSF.add hMod.2.1,(lpNorm_add_le hSF hp).trans ?_⟩
  have hSFbound := (lpNorm_add_le (g := jets Fsum) hS hp).trans (add_le_add hSlow.2.2 hFastJet.2)
  exact (add_le_add hSFbound hMod.2.2).trans_eq (by rw [add_mul,add_mul])

end ChaplyginBlowup.Acoustic
