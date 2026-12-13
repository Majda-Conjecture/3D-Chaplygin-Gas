import ChaplyginBlowup.ProjectedSoundProfiles

/-! The same forced transverse solution cancels the entire transverse
part of the actual next remainder, including on the closed time faces. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

private theorem profileLinearized_add_of_differentiableAt (Z : SpaceTime → SoundState) (V W : SoundProfile)
    (w : SpaceTime × ℝ) (hV : DifferentiableAt ℝ V w) (hW : DifferentiableAt ℝ W w) :
    profileLinearized Z (fun z => V z+W z) w = profileLinearized Z V w+profileLinearized Z W w := by
  have hD : fderiv ℝ (fun z => V z+W z) w = fderiv ℝ V w+fderiv ℝ W w :=
    (hV.hasFDerivAt.add hW.hasFDerivAt).fderiv
  have hSlow : profileSlowJet (fun z => V z+W z) w = profileSlowJet V w+profileSlowJet W w := by
    unfold profileSlowJet
    rw [hD,add_comp]
  simp only [profileLinearized,hSlow,soundJetResidual,add_apply,map_add,LinearMap.add_apply]
  abel

theorem eqOn_profileRemainder_increment_of_readouts {O : Set SpaceTime} (hO : IsOpen O)
    (Z : SpaceTime → SoundState) (V W G R R' : SoundProfile) :
    let Ω := O ×ˢ (univ : Set ℝ)
    DifferentiableOn ℝ V Ω → DifferentiableOn ℝ W Ω →
    EqOn R (fun w => profileLinearized Z V w+G w) Ω →
    EqOn R' (fun w => profileLinearized Z (fun z => V z+W z) w+G w) Ω →
    EqOn R' (fun w => R w+profileLinearized Z W w) Ω := by
  intro Ω hV hW hR hR' w hw
  have hN := (hO.prod isOpen_univ).mem_nhds hw
  rw [hR' hw]
  change _ = R w+profileLinearized Z W w
  rw [hR hw]
  change profileLinearized Z (fun z => V z+W z) w+G w =
    (profileLinearized Z V w+G w)+profileLinearized Z W w
  rw [profileLinearized_add_of_differentiableAt Z V W w
    ((hV w hw).differentiableAt hN) ((hW w hw).differentiableAt hN)]
  abel

set_option maxHeartbeats 4900000 in
theorem profileRemainder_isLongitudinal_on_closedLabels_of_forced_transverse {T : ℝ} (hT : 0 < T)
    (v m X : SpaceTime → Space) (c : SpaceTime → ℝ) (κ : SpaceTime × ℝ → Space)
    (R R' : SoundProfile) {K : Set Space} :
    let I := Icc (0:ℝ) T
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let B (w : SpaceTime × ℝ) : SoundState := (κ w,0)
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ κ Ω →
    ContinuousOn X S → ContinuousOn m S → ContinuousOn R' Ω →
    (∀ t ∈ I, ∀ y ∈ K, m (t,X (t,y)) ≠ 0) →
    EqOn R' (fun w => R w+profileLinearized Z B w) (O ×ˢ univ) →
    (∀ t ∈ Ioo 0 T, ∀ y ∈ K, ∀ θ, let z : SpaceTime := (t,X (t,y))
      materialDerivative v (fun x => κ (x,θ)) z =
        Ray.amplitudeRhs (velocityJacobian v z) (m z) (κ (z,θ))-
          phaseTransverse (m z) (R (z,θ)).fst) →
    ∀ t ∈ I, ∀ y ∈ K, ∀ θ, ∃ a : ℝ, (R' ((t,X (t,y)),θ)).fst = a • m (t,X (t,y)) := by
  intro I O S Ω Z B hv hc hκ hX hm hR hN hRead hRate t ht y hy θ
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  let path (s : ℝ) : SpaceTime := (s,X (s,y))
  let a (s : ℝ) := m (path s)
  let b (s : ℝ) := (R' (path s,θ)).fst
  have hXy : ContinuousOn (fun s => X (s,y)) I := hX.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs,mem_univ _⟩)
  have hPath : ContinuousOn path I := continuous_id.continuousOn.prodMk hXy
  have hPathMap : MapsTo path I S := fun _ hs => ⟨hs,mem_univ _⟩
  have ha : ContinuousOn a I := hm.comp hPath hPathMap
  have hb : ContinuousOn b I := (hR.comp (hPath.prodMk continuousOn_const)
    (fun s hs => ⟨hPathMap hs,mem_univ θ⟩)).fst
  have hNonzero (s : ℝ) (hs : s ∈ I) : ‖a s‖^2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (hN s hs y hy))
  have hCont : ContinuousOn (fun s => phaseTransverse (a s) (b s)) I := by
    have hInner : ContinuousOn (fun s => inner ℝ (a s) (b s)) I := ha.inner hb
    apply (hb.sub ((hInner.div (ha.norm.pow 2) hNonzero).smul ha)).congr
    intro s _
    change phaseTransverse (a s) (b s) = b s-(inner ℝ (a s) (b s)/‖a s‖^2) • a s
    rw [phaseTransverse,sub_apply,one_apply_eq_self,phaseLongitudinal_apply]
  have hEq (s : ℝ) (hs : s ∈ Ioo 0 T) : phaseTransverse (a s) (b s) = 0 := by
    let z := path s
    have hz : z ∈ O := ⟨hs,mem_univ _⟩
    have hw : (z,θ) ∈ O ×ˢ (univ : Set ℝ) := ⟨hz,mem_univ θ⟩
    have hvd := ((hv.mono hOS).differentiableOn (by simp) z hz).differentiableAt (hO.mem_nhds hz)
    have hcd := ((hc.mono hOS).differentiableOn (by simp) z hz).differentiableAt (hO.mem_nhds hz)
    have hBd : DifferentiableAt ℝ B (z,θ) :=
      (((hκ.prodMk contDiffOn_const).mono (prod_mono hOS Subset.rfl)).differentiableOn (by simp) (z,θ) hw)
        |>.differentiableAt ((hO.prod isOpen_univ).mem_nhds hw)
    have hLin : profileLinearized Z B (z,θ) = soundLinearization v c (fun x => κ (x,θ)) 0 z :=
      profileLinearized_eq_slice hvd hcd hBd
    have hM : m z ≠ 0 := hN s (Ioo_subset_Icc_self hs) y hy
    obtain ⟨d,hd⟩ := longitudinal_remainder_of_forced_amplitude (c := c) hM (hRate s hs y hy θ)
    apply (phaseTransverse_eq_zero_iff hM).mpr
    refine ⟨d,?_⟩
    change (R' (z,θ)).fst = _
    rw [hRead hw,Prod.fst_add,hLin,add_comm]
    exact hd
  have hZero : phaseTransverse (a t) (b t) = 0 :=
    EqOn.of_subset_closure (s := Ioo (0:ℝ) T) (t := I) hEq hCont continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hT.ne]) ht
  exact (phaseTransverse_eq_zero_iff (hN t ht y hy)).mp hZero

end ChaplyginBlowup.Acoustic
