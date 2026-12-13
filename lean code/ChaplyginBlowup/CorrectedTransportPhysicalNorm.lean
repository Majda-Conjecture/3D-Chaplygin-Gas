import ChaplyginBlowup.CorrectedTransportCommutatorNorm
import ChaplyginBlowup.CorrectedTransportWords
import ChaplyginBlowup.SlabSobolevFromSlices
import ChaplyginBlowup.SmoothBackgroundSobolevTrace
import ChaplyginBlowup.L2MeasureComparison

/-! The mass-slab norm of the actual transport commutator in the flow
trace. High background derivatives multiply the fixed low z norm. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Helmholtz

/-- Compare the mass norm with the norm of a given Bochner representative
of the same physical field. -/
theorem lpNorm_slabMass_le_of_time_representative {T C : ℝ} {ρ : SpaceTime → ℝ} (hC : 0 ≤ C)
    (hUpper : ∀ᵐ y ∂slabVolume T, ρ y ≤ C) (f : SpaceTime → Space)
    (hf : MemLp f 2 ((timeMeasure T).prod (volume : Measure Space)))
    (V : TimeL2 T SpatialL2) (hV : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), V t x = f (t,x)) :
    lpNorm f 2 (slabMassMeasure T ρ) ≤ Real.sqrt C*‖V‖ := by
  let g := hf.toLp f
  have hnorm : slabL2Slices T g = V := by
    apply Lp.ext
    filter_upwards [slabL2Slices_ae g,Measure.ae_ae_eq_curry_of_prod hf.coeFn_toLp,hV] with t ht h₁ h₂
    apply Lp.ext
    filter_upwards [ht,h₁,h₂] with x hx hx' hv
    exact (hx.trans hx').trans hv.symm
  have hCmp := slabMassMeasure_le_smul_volume hUpper
  rw [slabVolume_eq_prod] at hCmp
  obtain ⟨J,hJ,hRep⟩ := exists_L2_measureComparison (E := Space) hC hCmp
  have hac := Measure.absolutelyContinuous_of_le_smul hCmp
  have hr : (J g : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ] f := (hRep g).trans (hac.ae_le hf.coeFn_toLp)
  have hL := (Lp.memLp (J g)).ae_eq hr
  have he : lpNorm f 2 (slabMassMeasure T ρ) = ‖J g‖ := by
    rw [← toReal_eLpNorm hL.1,Lp.norm_def,eLpNorm_congr_ae hr]
  rw [he,← hnorm,LinearIsometryEquiv.norm_map]
  exact J.le_of_opNorm_le hJ g

set_option maxHeartbeats 4700000 in
/-- Real vector contribution from the kth component of v in [D,∂ᴵ]z. -/
theorem exists_correctedTransportPart_physical_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ {T c₀ c₁ : ℝ} (hT : 0 < T), 0 < c₀ → 0 ≤ c₁ →
    ∀ {n b : ℕ}, 5 ≤ b → b ≤ n →
    ∀ (v : SpaceTime → Space) (c ρ : SpaceTime → ℝ),
    let I := Icc (0:ℝ) T
    (∀ᵐ y ∂slabVolume T, c₀ ≤ ρ y ∧ ρ y ≤ c₁) →
    ContDiffOn ℝ ∞ v (slabInterior T) → (∀ t : I, ContDiff ℝ ∞ (fun x : Space => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
    ∀ (U : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => U l t)) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), U [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    ∀ (z : List Space → SpaceTime → Space) (Z : List Space → spaceFirstL2 T),
    let V (l : List Space) := (slabSpatialSlices T).symm (Z l)
    HasTimeL2SpatialWeakDerivativesTo n V →
    (∀ l : List Space, l.length ≤ n → (MemLp (z l) 2 (slabMassMeasure T ρ)) ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), V l t x = z l (t,x)) →
    ∀ k : Fin 3, ∀ w : List (Fin 3), w.length ≤ n →
      let g := correctedTransportPart v z k (w.map axis)
      MemLp g 2 (slabMassMeasure T ρ) ∧ lpNorm g 2 (slabMassMeasure T ρ) ≤
        Real.sqrt c₁*((2:ℝ)^w.length*D)*
        (‖spatialSobolevTraceSize U n‖*((3:ℝ)^(b+1)*labelTimeSobolevNorm Z b)+
         (1+‖spatialSobolevTraceSize U b‖)*((3:ℝ)^(n+1)*labelTimeSobolevNorm Z n)) := by
  obtain ⟨C,hC,hEst⟩ := exists_materialTransport_commutator_wordL2_bound (K := AcousticFibre) (L := Space) (E := Space)
  let e (k : Fin 3) := (EuclideanSpace.proj k : Space →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ ℝ Space)
  let M (k : Fin 3) := (lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space).comp (e k)
  let D := C*(1+∑ i : Fin 3, ‖M i‖)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D,hD,?_⟩
  intro T c₀ c₁ hT h₀ h₁ n b hb hbn v c ρ I hρ hv hvS hcS U hU hU₀ z Z V hV hz k w hw g
  let s (t : ℝ) := projIcc 0 T hT.le t
  let f (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hf (t : I) : ContDiff ℝ ∞ (f t) := energyPairMap.contDiff.comp (((hcS t).sub contDiff_const).prodMk (hvS t))
  let a (t : ℝ) (l : List Space) := orderedDerivative l (f (s t))
  let A (t : ℝ) (l : List Space) := U l (s t)
  have hCap := (hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (n := n) le_rfl U f hf hU hU₀).map
    (WithLp.sndL 2 ℝ ℝ Space) hf
  have hm := correctedTransportPart_memLp hv hCap hvS z (fun l hl => (hz l hl).1) k (w.map axis)
    (by simpa only [List.length_map] using hw)
  have hCmp := slabVolume_le_massMeasure h₀ (hρ.mono fun _ h => h.1)
  have hVol : MemLp g 2 ((timeMeasure T).prod (volume : Measure Space)) := by
    rw [← slabVolume_eq_prod]
    exact (hm.smul_measure ENNReal.ofReal_ne_top).mono_measure hCmp
  let G := slabL2Slices T (hVol.toLp g)
  have hG : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), G t x = g (t,x) := by
    filter_upwards [slabL2Slices_ae (hVol.toLp g),Measure.ae_ae_eq_curry_of_prod hVol.coeFn_toLp] with t ht h₁'
    filter_upwards [ht,h₁'] with x hx hx'
    exact hx.trans hx'
  have hAC (t : ℝ) (l : List Space) (hl : l.length ≤ n) :
      (A t l : Space → AcousticFibre) =ᵐ[volume] a t l := by
    induction l with
    | nil => exact hU₀ (s t)
    | cons d l ih =>
      have hl' : l.length < n := Nat.lt_of_succ_le hl
      have hSm := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hf (s t)).contDiffOn)
      exact (hU (s t) l d (by omega)).ae_eq_fderiv_of_contDiff hSm (ih hl'.le)
  have hMax (t : ℝ) (m j : ℕ) (hj : j ≤ m) :
      spatialWordMaximum (A t) j ≤ ‖spatialSobolevTraceSize U m‖ := by
    apply Finset.sup'_le
    intro i _
    exact ((U ((List.ofFn i).map axis)).norm_coe_le_norm (s t)).trans (norm_coordinate_traceWord_le_sobolevTraceSize U hj i)
  let L := 1+‖spatialSobolevTraceSize U b‖
  let H := ‖spatialSobolevTraceSize U n‖
  have hL : 0 < L := by dsimp only [L]; positivity
  have hH : 0 ≤ H := norm_nonneg _
  have hB : ∀ᵐ t ∂timeMeasure T,
      (∀ l, ContDiff ℝ ∞ (a t l)) ∧ (∀ l (i : Fin 3) x, fderiv ℝ (a t l) x (axis i) = a t (axis i::l) x) ∧
      (∀ l : List Space, l.length ≤ n → (A t l : Space → AcousticFibre) =ᵐ[volume] a t l) ∧
      HasSpatialWeakDerivativesTo n (A t) ∧ (∀ j ≤ b, spatialWordMaximum (A t) j ≤ L) ∧
      (∀ j ≤ n, spatialWordMaximum (A t) j ≤ H) := by
    exact Eventually.of_forall fun t => ⟨fun l => contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l
      (hf (s t)).contDiffOn),fun _ _ _ => rfl,hAC t,fun l d hl => hU (s t) l d (by omega),
      fun j hj => (hMax t b j hj).trans (le_add_of_nonneg_left zero_le_one),hMax t n⟩
  let ps := commutatorPartitions w
  have hReps : ∀ᵐ t ∂timeMeasure T, ∀ p ∈ ps.toFinset, ∀ᵐ x ∂(volume : Measure Space),
      V ((k::p.2).map axis) t x = z (axis k::p.2.map axis) (t,x) := by
    classical
    apply ps.toFinset.eventually_all.mpr
    intro p hp
    have hs' := commutatorPartitions_right_length (List.mem_toFinset.mp hp : p ∈ commutatorPartitions w)
    exact (hz ((k::p.2).map axis) (by simp only [List.length_map,List.length_cons]; omega)).2
  have hTerm : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      G t x = ((commutatorPartitions w).map (fun p y =>
        M k (a t (p.1.map axis) y) (V ((k::p.2).map axis) t y))).sum x := by
    classical
    filter_upwards [ae_timeInterior T,hG,hReps] with t ht hgt hreps
    filter_upwards [hgt,ps.toFinset.eventually_all.mpr hreps] with x hGx hRep
    rw [hGx]
    have hCoeff (l : List Space) :
        orderedDerivative (l.map fun d => ((0,d) : SpaceTime)) (fun y => v y k) (t,x) = e k (a t l x) := by
      have hs : s t = ⟨t,Ioo_subset_Icc_self ht⟩ := projIcc_of_mem hT.le (Ioo_subset_Icc_self ht)
      rw [← spatialWord_on_timeSlice (f := fun y : SpaceTime => v y k) (slabInterior T).isOpen
        ((EuclideanSpace.proj k : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn hv) (fun y => ⟨ht,mem_univ y⟩) l x]
      change orderedDerivative l ((e k) ∘ f ⟨t,Ioo_subset_Icc_self ht⟩) x = e k (a t l x)
      rw [orderedDerivative_map isOpen_univ l (e k) (hf _).contDiffOn (mem_univ x)]
      simp only [a,hs,Function.comp_apply]
    change correctedTransportPart v z k (w.map axis) (t,x) = _
    rw [correctedTransportPart,commutatorPartitions_map,List.map_map]
    have hSum (l : List (List (Fin 3) × List (Fin 3))) (hl : ∀ p ∈ l, p ∈ ps.toFinset) :
        (l.map (fun p (y : SpaceTime) => orderedDerivative ((p.1.map axis).map fun d => ((0,d) : SpaceTime))
          (fun y => v y k) y • z (axis k::p.2.map axis) y)).sum (t,x) =
        (l.map (fun p (y : Space) => M k (a t (p.1.map axis) y) (V ((k::p.2).map axis) t y))).sum x := by
      induction l with
      | nil => rfl
      | cons p l ih =>
        simp only [List.map_cons,List.sum_cons,Pi.add_apply]
        have hVal : V (axis k::p.2.map axis) t x = z (axis k::p.2.map axis) (t,x) := hRep p (hl p List.mem_cons_self)
        rw [hCoeff,hVal,ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))]
        rfl
    exact hSum ps (fun _ h => List.mem_toFinset.mpr h)
  have hNorm := hEst a A V (M k) w k b n hb hbn hw hV hL hH hB G hTerm
  have hDom (j : ℕ) : ‖timeSpatialWordControl V j‖ ≤ (3:ℝ)^(j+1)*labelTimeSobolevNorm Z j :=
    norm_spatialWordTimeControl_le_of_wordMaximum Z j (labelTimeSobolevNorm_nonneg _ _)
      (fun _ hj => spatialWordMaximum_le_labelTimeSobolevNorm _ hj)
  have hMC : C*‖M k‖ ≤ D := mul_le_mul_of_nonneg_left ((Finset.single_le_sum (f := fun i => ‖M i‖)
    (fun i _ => norm_nonneg _) (Finset.mem_univ k)).trans (le_add_of_nonneg_left zero_le_one)) hC.le
  have hTop := lpNorm_slabMass_le_of_time_representative h₁ (hρ.mono fun _ h => h.2) g hVol G hG
  refine ⟨hm,hTop.trans ?_⟩
  rw [mul_assoc (Real.sqrt c₁) ((2:ℝ)^w.length*D)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact hNorm.trans (mul_le_mul (mul_le_mul_of_nonneg_left hMC (by positivity))
    (add_le_add (mul_le_mul_of_nonneg_left (hDom b) hH) (mul_le_mul_of_nonneg_left (hDom n) hL.le))
    (by positivity) (by positivity))

end ChaplyginBlowup.Acoustic
