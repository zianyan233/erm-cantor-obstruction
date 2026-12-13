import AnchorPattern.Tensor
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! ## Separation -/
/-! Forgetting selectors: finite anchors can be kept while missing an arbitrary compact set. -/
open Set Filter MeasureTheory Topology
namespace Anchor
noncomputable section

lemma separateBranches {p q : Branch} (h : p ≠ q) :
    ∀ᶠ d in atTop, stem d p ≠ stem d q := by
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := by
    by_contra! he
    exact h (funext he)
  filter_upwards [eventually_ge_atTop (i+1)] with d hd
  intro e
  have t := congrFun (stemOfLe hd e) 0
  exact hi (by simpa only [stem,child_head] using t)

variable (A : Set Branch)

def shadow (d : ℕ) := stem d ⁻¹' (stem d '' A)

lemma shadowClosed (d : ℕ) : IsClosed (shadow A d) :=
  (Set.toFinite _).isClosed.preimage (stemCont d)

lemma shadowAnti : Antitone (shadow A) := by
  intro d e h p hp
  obtain ⟨q,hq,eq⟩ := hp
  exact ⟨q,hq,stemOfLe h eq⟩

lemma shadowInter (ha : A.Finite) : (⋂ d, shadow A d) = A := by
  ext p
  constructor
  · intro hp
    by_contra h
    have t : ∀ᶠ d in atTop, ∀ q ∈ A, stem d q ≠ stem d p :=
      ha.eventually_all.mpr fun q hq => separateBranches (fun e => h (e ▸ hq))
    obtain ⟨d,hd⟩ := t.exists
    obtain ⟨q,hq,eq⟩ := mem_iInter.mp hp d
    exact hd q hq eq
  · exact fun hp => mem_iInter.mpr fun _ => ⟨p,hp,rfl⟩

lemma shadowApart (ha : A.Finite) {B : Set Branch} (hb : IsCompact B)
    (hd : Disjoint A B) : ∀ᶠ d in atTop, Disjoint (shadow A d) B := by
  have ex : ∃ d, Disjoint (shadow A d) B := by
    by_contra! h
    let S := fun d => shadow A d ∩ B
    have ht : ∀ d, S (d+1) ⊆ S d :=
      fun d => inter_subset_inter (shadowAnti A d.le_succ) Subset.rfl
    have hn : ∀ d, (S d).Nonempty := fun d => not_disjoint_iff_nonempty_inter.mp (h d)
    have hc : ∀ d, IsClosed (S d) := fun d => (shadowClosed A d).inter hb.isClosed
    obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
      ht hn (hc 0).isCompact hc
    have ap : p ∈ ⋂ d, shadow A d := mem_iInter.mpr fun d => (mem_iInter.mp hp d).1
    rw [shadowInter A ha] at ap
    exact Set.disjoint_left.mp hd ap (mem_iInter.mp hp 0).2
  obtain ⟨d,h⟩ := ex
  filter_upwards [eventually_ge_atTop d] with e he
  exact h.mono_left (shadowAnti A he)

lemma eventuallySeparate (ha : A.Finite) : ∀ᶠ d in atTop, Set.InjOn (stem d) A := by
  have hh : ∀ᶠ d in atTop, ∀ p ∈ A, ∀ q ∈ A, stem d p = stem d q → p = q := by
    apply ha.eventually_all.mpr
    intro p _
    apply ha.eventually_all.mpr
    intro q _
    by_cases e : p = q
    · exact Eventually.of_forall fun _ _ => e
    filter_upwards [separateBranches e] with _ h
    exact fun t => False.elim (h t)
  exact hh.mono fun _ h _ hp _ hq => h _ hp _ hq

variable {X H : Type} (F : H → Set X) (f : Branch → X)

def Separates : Prop :=
  ∀ A : Set Branch, A.Finite → A.Nonempty → ∀ B : Set Branch,
    IsCompact B → Disjoint A B →
      ∃ h, (∀ p ∈ A, f p ∉ F h) ∧ ∀ q ∈ B, f q ∈ F h

theorem fromWitness (T : Template X)
    (acts : ∀ d s j a, ∃ h, T d s j a = (F h)ᶜ)
    (witness : ∀ d, ∀ s : Finset (Addr d), s.Nonempty → ∃ j, Witness T f d s j) :
    Separates F f := by
  classical
  intro A ha ne B hb hd
  obtain ⟨d,inj,apart⟩ := ((eventuallySeparate A ha).and (shadowApart A ha hb hd)).exists
  let s := ha.toFinset.image (stem d)
  have mem : ∀ i, i ∈ s ↔ i ∈ stem d '' A := fun i => by simp [s]
  have ns : s.Nonempty := by
    obtain ⟨p,hp⟩ := ne
    exact ⟨stem d p,(mem _).mpr ⟨p,hp,rfl⟩⟩
  have ex : ∀ i : s, ∃ p ∈ A, stem d p = i.val :=
    fun i => (mem _).mp i.property
  choose a ha' he using ex
  obtain ⟨j,hj⟩ := witness d s ns
  obtain ⟨h,eh⟩ := acts d s j (fun u => f (a u))
  obtain ⟨yes,no⟩ := hj a he
  rw [eh] at yes no
  refine ⟨h,?_,?_⟩
  · intro p hp
    let i : s := ⟨stem d p,(mem _).mpr ⟨p,hp,rfl⟩⟩
    have eq : a i = p := inj (ha' i) hp (he i)
    rw [← eq]
    exact yes i
  · intro q hq
    have out : stem d q ∉ s := fun h => Set.disjoint_left.mp apart ((mem _).mp h) hq
    exact not_not.mp (no q out)
end
end Anchor

/-! ## Sharp -/
/-! A Cantor witness gives one law with worst compatible error supremum one, at every size. -/
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace Anchor
noncomputable section

theorem branchLaw :
    ∃ Q : Measure Branch, IsProbabilityMeasure Q ∧ NullSingletonClass Q := by
  let v := volume.restrict (Ico (0:ℝ) 1)
  have : IsProbabilityMeasure v :=
    ⟨by simp [v,Real.volume_Ico]⟩
  have unc : ¬ Countable ℝ := by
    intro hc
    have z := (Set.to_countable (univ : Set ℝ)).measure_zero v
    exact one_ne_zero (measure_univ.symm.trans z)
  let e : ℝ ≃ᵐ Branch := PolishSpace.measurableEquivNatBoolOfNotCountable unc
  refine ⟨v.map e,Measure.isProbabilityMeasure_map e.measurable.aemeasurable,?_⟩
  constructor
  intro p
  have eq : e ⁻¹' {p} = {e.symm p} := by
    ext x
    exact e.toEquiv.eq_symm_apply.symm
  rw [Measure.map_apply e.measurable (measurableSet_singleton _),eq]
  exact measure_singleton _

variable {X H : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (F : H → Set X) {f : Branch → X}

lemma almostMaximal (hm : ∀ h, MeasurableSet (F h)) (hf : IsClosedEmbedding f)
    (sep : Separates F f) (Q : Measure Branch) [IsProbabilityMeasure Q]
    [NullSingletonClass Q] {A : Set Branch} (ha : A.Finite) (hne : A.Nonempty)
    {r : ℝ≥0∞} (hr : r < 1) :
    ∃ h, (∀ p ∈ A, f p ∉ F h) ∧ r < Q.map f (F h) := by
  have hu : Q Aᶜ = 1 := by
    rw [prob_compl_eq_one_sub ha.measurableSet,ha.measure_zero Q,tsub_zero]
  obtain ⟨K,hk,hco,hp⟩ := ha.measurableSet.compl.exists_lt_isCompact (hr.trans_eq hu.symm)
  obtain ⟨h,fit,miss⟩ := sep A ha hne K hco (Set.disjoint_left.mpr fun _ hx hy => hk hy hx)
  refine ⟨h,fit,?_⟩
  rw [Measure.map_apply hf.continuous.measurable (hm h)]
  exact hp.trans_le (measure_mono miss)

theorem inRange (hf : IsClosedEmbedding f) (Q : Measure Branch) [IsProbabilityMeasure Q] (k : ℕ) :
    ∀ᵐ w ∂law (Q.map f) k, ∀ i, w i ∈ Set.range f := by
  have h := hf.continuous.measurable
  have ae : ∀ᵐ x ∂Q.map f, x ∈ Set.range f := by
    rw [ae_iff]
    change Q.map f (Set.range f)ᶜ = 0
    have e : f ⁻¹' (Set.range f)ᶜ = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => hx (mem_range_self x)
    rw [Measure.map_apply h hf.isClosed_range.measurableSet.compl,e,measure_empty]
  have := Measure.isProbabilityMeasure_map (μ := Q) h.aemeasurable
  apply ae_all_iff.mpr
  intro i
  exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k => Q.map f) (i := i) ae

def Sharp : Prop :=
  ∃ P : Measure X, IsProbabilityMeasure P ∧ (∃ h, P (F h) = 0) ∧
    ∀ k, 0 < k → ∀ᵐ w ∂law P k, ∀ r : ℝ≥0∞, r < 1 →
      ∃ h, (∀ i, w i ∉ F h) ∧ r < P (F h)

theorem sharpOfSeparation (hm : ∀ h, MeasurableSet (F h)) (hf : IsClosedEmbedding f)
    (sep : Separates F f) (ht : ∃ t, ∀ p, f p ∉ F t) : Sharp F := by
  obtain ⟨Q,hq,hs⟩ := branchLaw
  obtain ⟨t,h⟩ := ht
  have hm' := hf.continuous.measurable
  refine ⟨Q.map f,Measure.isProbabilityMeasure_map hm'.aemeasurable,⟨t,?_⟩,?_⟩
  · have e : f ⁻¹' F t = ∅ := eq_empty_iff_forall_notMem.mpr h
    rw [Measure.map_apply hm' (hm t),e,measure_empty]
  intro k hk
  filter_upwards [inRange hf Q k] with w hw
  choose p hp using hw
  intro r hr
  have ne : (Set.range p).Nonempty := ⟨p ⟨0,hk⟩,mem_range_self _⟩
  obtain ⟨a,fit,hi⟩ := almostMaximal F hm hf sep Q (finite_range p) ne hr
  exact ⟨a,fun i => hp i ▸ fit _ (mem_range_self i),hi⟩

omit [MetricSpace X] [BorelSpace X] in
theorem sharpFailure (h : Sharp F) : Failure F := by
  obtain ⟨P,hp,⟨t,ht⟩,maximal⟩ := h
  obtain ⟨a,ha,ha'⟩ := exists_between (zero_lt_one : (0 : ℝ≥0∞) < 1)
  refine ⟨P,hp,fun ε hε => ⟨t,ht.trans_lt hε⟩,a,ha,?_⟩
  have hh : Tendsto (prob P F {i | a ≤ P (F i)}) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    apply le_antisymm _ prob_le_one
    rw [← measure_univ (μ := law P k)]
    apply measure_mono_ae
    filter_upwards [maximal k hk] with w hw
    obtain ⟨i,fit,hi⟩ := hw a ha'
    exact fun _ => ⟨i,hi.le,fit⟩
  exact fun lim => one_ne_zero (tendsto_nhds_unique hh lim)
end
end Anchor

/-! ## Main -/
/-! Classification on Polish inputs, under finite feasible selection. -/
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal
namespace Anchor
noncomputable section
variable {X H : Type} (F : H → Set X) (color : X → Bool)

lemma uncoat {S : Set X} {f : Branch → X} (sep : Separates (fun i => F i ∪ Sᶜ) f) :
    (∀ p, f p ∈ S) ∧ Separates F f := by
  have inside : ∀ p, f p ∈ S := by
    intro p
    obtain ⟨_,hit,_⟩ := sep {p} (finite_singleton _) (singleton_nonempty _) ∅
      isCompact_empty (by simp)
    by_contra hn
    exact hit p (mem_singleton _) (Or.inr hn)
  refine ⟨inside,?_⟩
  intro A ha na B hb hd
  obtain ⟨i,hit,miss⟩ := sep A ha na B hb hd
  exact ⟨i,fun p hp h => hit p hp (Or.inl h),fun q hq =>
    (miss q hq).resolve_right (fun h => h (inside q))⟩

variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [IsCompletelyMetrizableSpace X]

def CantorWitness : Prop :=
  ∃ f : Branch → X, IsClosedEmbedding f ∧
    (∃ t b, ∀ p, f p ∉ F t ∧ color (f p) = b) ∧ Separates F f

def Selection : Prop :=
  ∀ Q : Measure X, IsProbabilityMeasure Q → ∀ c : ℝ≥0∞, Selectable Q F c

theorem necessity (hm : ∀ i, MeasurableSet (F i)) (hc : Measurable color)
    (sel : Selection F) (bad : Failure F) : CantorWitness F color := by
  obtain ⟨Q,hQ,⟨t,b,z,z'⟩,c,hcp,ht⟩ := extractObstruction F color hm hc bad
  let S := (F t ∪ {x | color x ≠ b})ᶜ
  have hs : MeasurableSet S := ((hm t).union (hc (measurableSet_singleton b).compl)).compl
  have hs' : Q Sᶜ = 0 := by
    rw [show Sᶜ = F t ∪ {x | color x ≠ b} from compl_compl _]
    exact measure_union_null z z'
  obtain ⟨T,act,meas,pool⟩ := lift Q F c hm ht (sel Q hQ c) S hs hs'
  obtain ⟨f,hf,hw⟩ := cantorFromPools Q T hcp (pressureSmall Q F c ht) meas pool
  have sep := fromWitness (fun h => F h ∪ Sᶜ) f T act hw
  obtain ⟨inside,full⟩ := uncoat F sep
  refine ⟨f,hf,⟨t,b,fun p => ?_⟩,full⟩
  exact ⟨fun h => inside p (Or.inl h),Classical.byContradiction fun h => inside p (Or.inr h)⟩

omit [SecondCountableTopology X] [IsCompletelyMetrizableSpace X] in
theorem sufficiency (hm : ∀ i, MeasurableSet (F i)) (w : CantorWitness F color) :
    Sharp F := by
  obtain ⟨f,hf,⟨t,_,ht⟩,sep⟩ := w
  exact sharpOfSeparation F hm hf sep ⟨t,fun p => (ht p).1⟩

theorem cantorCriterion (hm : ∀ i, MeasurableSet (F i)) (hc : Measurable color)
    (sel : Selection F) : Failure F ↔ CantorWitness F color :=
  ⟨necessity F color hm hc sel,fun w => sharpFailure F (sufficiency F color hm w)⟩

theorem sharpDichotomy (hm : ∀ i, MeasurableSet (F i)) (hc : Measurable color)
    (sel : Selection F) : Failure F ↔ Sharp F :=
  ⟨fun bad => sufficiency F color hm (necessity F color hm hc sel bad),sharpFailure F⟩

end
end Anchor

/-! ## Binary -/
/-! Specialization to the exact binary classification model on labeled examples. -/
open Set MeasureTheory Topology TopologicalSpace
namespace Anchor
noncomputable section

local instance : MetricSpace Bool := TopologicalSpace.metrizableSpaceMetric Bool

variable {X H : Type} (h : H → X → Bool)
def errorSet (i : H) : Set (X × Bool) := {z | h i z.1 ≠ z.2}

variable [MetricSpace X]
def BinaryPattern : Prop :=
  ∃ f : Branch → X, IsClosedEmbedding f ∧ ∃ t b, (∀ p, h t (f p) = b) ∧
    ∀ A : Set Branch, A.Finite → A.Nonempty → ∀ B : Set Branch, IsCompact B → Disjoint A B →
      ∃ i, (∀ p ∈ A, h i (f p) = b) ∧ ∀ q ∈ B, h i (f q) ≠ b

theorem forgetLabel : CantorWitness (errorSet h) Prod.snd ↔ BinaryPattern h := by
  constructor
  · rintro ⟨g,hg,⟨t,b,ht⟩,sep⟩
    let f := Prod.fst ∘ g
    have hf : Function.Injective f := fun p q e =>
      hg.injective (Prod.ext e ((ht p).2.trans (ht q).2.symm))
    refine ⟨f,hg.continuous.fst.isClosedEmbedding hf,t,b,?_,?_⟩
    · exact fun p => (not_not.mp (ht p).1).trans (ht p).2
    · intro A ha na B hb hd
      obtain ⟨i,fit,miss⟩ := sep A ha na B hb hd
      exact ⟨i,fun p hp => (not_not.mp (fit p hp)).trans (ht p).2,
        fun q hq eq => miss q hq (eq.trans (ht q).2.symm)⟩
  · rintro ⟨f,hf,t,b,ht,sep⟩
    let g := fun p => (f p,b)
    have hg : Continuous g := hf.continuous.prodMk continuous_const
    have gi : Function.Injective g := fun _ _ e => hf.injective (congrArg Prod.fst e)
    refine ⟨g,hg.isClosedEmbedding gi,⟨t,b,fun p => ⟨not_not.mpr (ht p),rfl⟩⟩,?_⟩
    intro A ha na B hb hd
    obtain ⟨i,fit,miss⟩ := sep A ha na B hb hd
    exact ⟨i,fun p hp => not_not.mpr (fit p hp),miss⟩

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [IsCompletelyMetrizableSpace X]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [IsCompletelyMetrizableSpace X] in
lemma errorMeas (hm : ∀ i, Measurable (h i)) (i : H) : MeasurableSet (errorSet h i) :=
  (measurableSet_eq_fun ((hm i).comp measurable_fst) measurable_snd).compl

theorem binaryCriterion (hm : ∀ i, Measurable (h i)) (sel : Selection (errorSet h)) :
    Failure (errorSet h) ↔ BinaryPattern h :=
  (cantorCriterion (errorSet h) Prod.snd (errorMeas h hm) measurable_snd sel).trans
    (forgetLabel h)

theorem binarySharp (hm : ∀ i, Measurable (h i)) (sel : Selection (errorSet h)) :
    Failure (errorSet h) ↔ Sharp (errorSet h) :=
  sharpDichotomy (errorSet h) Prod.snd (errorMeas h hm) measurable_snd sel

end
end Anchor

/-! ## Risk -/
/-! Exact empirical minimization and distribution-dependent expected errors. -/
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace Anchor
noncomputable section

variable {X H : Type} (F : H → Set X)

abbrev Rule (X H : Type) := (n : ℕ) → Word n X → H

def count {n : ℕ} (w : Word n X) (h : H) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => w i ∈ F h)).card

lemma countZero {n : ℕ} (w : Word n X) (h : H) :
    count F w h = 0 ↔ ∀ i, w i ∉ F h := by
  classical
  simp [count]

def Minimizes (D : Rule X H) : Prop := ∀ n w i, count F w (D n w) ≤ count F w i

variable [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]

def risk (D : Rule X H) (n : ℕ) := ∫⁻ w, P (F (D n w)) ∂law P n

theorem attainable (hr : approximate P F) (n : ℕ) :
    ∀ᵐ w ∂law P n, ∃ i, ∀ j, w j ∉ F i := by
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  have t := ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
    (Or.inr (ENNReal.natCast_ne_top n))
  rw [mul_zero] at t
  apply ge_of_tendsto t
  apply Eventually.of_forall
  intro k
  obtain ⟨i,hi⟩ := hr _ (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top k))
  let S := fun j : Fin n => (Function.eval j : Word n X → X) ⁻¹' F i
  apply le_trans _ ((measure_iUnion_fintype_le (law P n) S).trans _)
  · apply measure_mono
    intro w hw
    by_contra hn
    exact hw ⟨i,fun j hj => hn (mem_iUnion.mpr ⟨j,hj⟩)⟩
  · calc
      ∑ j, law P n (S j) ≤ ∑ _ : Fin n, (k : ℝ≥0∞)⁻¹ :=
        Finset.sum_le_sum fun j _ =>
          ((measurePreserving_eval (fun _ : Fin n => P) j).measure_preimage_le (F i)).trans hi.le
      _ = _ := by simp

lemma fits (hr : approximate P F) {D : Rule X H} (hd : Minimizes F D) (n : ℕ) :
    ∀ᵐ w ∂law P n, ∀ i, w i ∉ F (D n w) := by
  filter_upwards [attainable F P hr n] with w hw
  obtain ⟨i,hi⟩ := hw
  exact (countZero F _ _).mp (Nat.eq_zero_of_le_zero
    ((hd n w i).trans_eq ((countZero F _ _).mpr hi)))

lemma riskBound (hr : approximate P F) {D : Rule X H} (hd : Minimizes F D)
    (n : ℕ) (a : ℝ≥0∞) : risk F P D n ≤ a + prob P F {i | a ≤ P (F i)} n := by
  let S := capable F {i | a ≤ P (F i)} n
  have up : ∀ᵐ w ∂law P n, P (F (D n w)) ≤ a + S.indicator 1 w := by
    filter_upwards [fits F P hr hd n] with w hw
    by_cases e : a ≤ P (F (D n w))
    · have h : w ∈ S := ⟨D n w,e,hw⟩
      rw [Set.indicator_of_mem h,Pi.one_apply]
      exact prob_le_one.trans le_add_self
    · exact (le_of_not_ge e).trans le_self_add
  apply (lintegral_mono_ae up).trans
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  exact add_le_add_right (lintegral_indicator_one_le _) _

theorem safeRisk (hf : ¬ Failure F) (hr : approximate P F) {D : Rule X H}
    (hd : Minimizes F D) : Tendsto (risk F P D) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have h := ENNReal.half_pos hε.ne'
  have t : Tendsto (prob P F {i | ε / 2 ≤ P (F i)}) atTop (𝓝 0) := by
    by_contra ht
    exact hf ⟨P,inferInstance,hr,ε / 2,h,ht⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.mp t _ h] with n hn
  exact (riskBound F P hr hd n _).trans ((add_le_add_right hn _).trans_eq ε.add_halves)
end
end Anchor

/-! ## ERM -/
/-! The characterization for any admissible family of ERMs admitting feasible threshold selection. -/
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal
namespace Anchor
noncomputable section

variable {X H : Type} [MeasurableSpace X] (F : H → Set X) (D : Set (Rule X H))

/-- Rules are genuine empirical minimizers on all samples.  The expected risk is well defined. -/
def Legal : Prop :=
  ∀ A ∈ D, Minimizes F A ∧ ∀ P : Measure X, IsProbabilityMeasure P → approximate P F →
    ∀ n, AEMeasurable (fun w => P (F (A n w))) (law P n)

/-- On inputs with a fitting hypothesis above a specified threshold, the family contains
a rule choosing such a fit.  On any other input this condition imposes no tie-breaking. -/
def Priority : Prop :=
  ∀ P : Measure X, IsProbabilityMeasure P → ∀ r : ℝ≥0∞, r < 1 → ∃ A ∈ D,
    ∀ n w, (∃ i, (∀ j, w j ∉ F i) ∧ r < P (F i)) → r < P (F (A n w))

def Universal : Prop :=
  ∀ P : Measure X, IsProbabilityMeasure P → approximate P F →
    ∀ A ∈ D, Tendsto (risk F P A) atTop (𝓝 0)

def Extreme : Prop :=
  ∃ P : Measure X, IsProbabilityMeasure P ∧ (∃ i, P (F i) = 0) ∧
    ∀ r : ℝ≥0∞, r < 1 → ∃ A ∈ D, ∀ n, 0 < n → r ≤ risk F P A n

theorem noFailure (ok : Legal F D) (h : ¬ Failure F) : Universal F D :=
  fun P _ hr A ha => safeRisk F P h hr (ok A ha).1

theorem extremeOfSharp (sel : Priority F D) (h : Sharp F) : Extreme F D := by
  obtain ⟨P,hp,teacher,hmax⟩ := h
  refine ⟨P,hp,teacher,?_⟩
  intro r hr
  obtain ⟨A,ha,high⟩ := sel P hp r hr
  refine ⟨A,ha,?_⟩
  intro n hn
  have b : ∀ᵐ w ∂law P n, r ≤ P (F (A n w)) := (hmax n hn).mono
    fun w hw => (high n w (hw r hr)).le
  have t := lintegral_mono_ae b
  rw [lintegral_const,measure_univ,mul_one] at t
  exact t

theorem extremeFailure (h : Extreme F D) : ¬ Universal F D := by
  obtain ⟨P,hp,⟨t,ht⟩,hard⟩ := h
  intro u
  obtain ⟨r,hr,hr'⟩ := exists_between (zero_lt_one : (0 : ℝ≥0∞) < 1)
  obtain ⟨A,ha,b⟩ := hard r hr'
  have hlim := u P hp (fun ε hε => ⟨t,ht.trans_lt hε⟩) A ha
  have up : ∀ᶠ n in atTop, r ≤ risk F P A n :=
    (eventually_gt_atTop 0).mono b
  exact hr.not_ge (ge_of_tendsto hlim up)

local instance : MetricSpace Bool := TopologicalSpace.metrizableSpaceMetric Bool
variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [IsCompletelyMetrizableSpace X]
    (h : H → X → Bool) (rules : Set (Rule (X × Bool) H))

theorem worstCase (hm : ∀ i, Measurable (h i)) (s : Selection (errorSet h))
    (ok : Legal (errorSet h) rules) (tie : Priority (errorSet h) rules) :
    ¬ Universal (errorSet h) rules ↔ Extreme (errorSet h) rules := by
  refine ⟨fun u => ?_,extremeFailure _ _⟩
  have f : Failure (errorSet h) := Classical.byContradiction (fun e => u (noFailure _ _ ok e))
  exact extremeOfSharp _ _ tie ((binarySharp h hm s).mp f)

theorem ermCriterion (hm : ∀ i, Measurable (h i)) (s : Selection (errorSet h))
    (ok : Legal (errorSet h) rules) (tie : Priority (errorSet h) rules) :
    Universal (errorSet h) rules ↔ ¬ BinaryPattern h := by
  constructor
  · intro u pattern
    have fail := (binaryCriterion h hm s).mpr pattern
    have strong := (binarySharp h hm s).mp fail
    exact extremeFailure _ _ (extremeOfSharp _ _ tie strong) u
  · intro absent
    exact noFailure _ _ ok (fun bad => absent ((binaryCriterion h hm s).mp bad))
end
end Anchor
