import AnchorPattern.Dichotomy

/-! ## Souslin -/
/-! Analytic ranges are measurable for the completion of every finite measure.
The same least-prefix path works for every completion. -/
open Set Filter MeasureTheory Topology TopologicalSpace
namespace Anchor
noncomputable section

variable {X : Type}

abbrev Code := ℕ → ℕ
def patch (G : Code → X) (t : List ℕ) : Set X :=
  {x | ∃ u, PiNat.res u t.length = t ∧ G u = x}

lemma patchRoot (G : Code → X) : patch G [] = range G := by ext; simp [patch]
lemma patchDown (G : Code → X) (x : X) (t : List ℕ) (hx : x ∈ patch G t) :
    ∃ i, x ∈ patch G (i :: t) := by
  obtain ⟨u,hu,rfl⟩ := hx
  exact ⟨u t.length,u,by simp only [List.length_cons,PiNat.res_succ,hu],rfl⟩

variable (Z : List ℕ → Set X)
lemma digitExists (t : List ℕ) (x : X) :
    ∃ i, x ∈ Z (i :: t) ∨ ¬ ∃ j, x ∈ Z (j :: t) := by
  by_cases h : ∃ j, x ∈ Z (j :: t)
  · exact ⟨_,Or.inl h.choose_spec⟩
  · exact ⟨0,Or.inr h⟩

def digit (t : List ℕ) (x : X) : ℕ := by
  classical
  exact Nat.find (digitExists Z t x)
def walk (x : X) : ℕ → List ℕ
  | 0 => []
  | n + 1 => digit Z (walk x n) x :: walk x n
def path (x : X) : Code := fun n => digit Z (walk Z x n) x

lemma pathRes (x : X) (n : ℕ) : PiNat.res (path Z x) n = walk Z x n := by
  induction n with
  | zero => rfl
  | succ n h => rw [PiNat.res_succ,h]; rfl

lemma pathStays (x : X) (h : x ∈ Z []) (down : ∀ t, x ∈ Z t → ∃ n, x ∈ Z (n :: t))
    (n : ℕ) : x ∈ Z (PiNat.res (path Z x) n) := by
  classical
  rw [pathRes]
  induction n with
  | zero => exact h
  | succ n ih =>
    exact (Nat.find_spec (digitExists Z (walk Z x n) x)).resolve_right
      (not_not.mpr (down _ ih))

variable [TopologicalSpace X] [T2Space X] {G : Code → X}

lemma pathMatches (hc : Continuous G) (hz : ∀ t, Z t ⊆ closure (patch G t))
    (x : X) (h : x ∈ Z []) (down : ∀ t, x ∈ Z t → ∃ n, x ∈ Z (n :: t)) :
    G (path Z x) = x := by
  by_contra hn
  obtain ⟨U,V,hu,hv,h1,h2,sep⟩ := t2_separation hn
  obtain ⟨_,⟨y,d,rfl⟩,hin,sub⟩ := (PiNat.isTopologicalBasis_cylinders
    (fun _ => ℕ)).mem_nhds_iff.mp ((hu.preimage hc).mem_nhds h1)
  rw [← PiNat.mem_cylinder_iff_eq.mp hin] at sub
  obtain ⟨_,ha,u,hu',rfl⟩ := mem_closure_iff.mp
    (hz _ (pathStays Z x h down d)) V hv h2
  simp only [PiNat.res_length] at hu'
  exact disjoint_left.mp sep (sub (show u ∈ PiNat.cylinder (path Z x) d by
    rw [PiNat.cylinder_eq_res]; exact hu')) ha

variable [MeasurableSpace X] [BorelSpace X] (P : Measure X) [IsFiniteMeasure P]
def hull (G : Code → X) (t : List ℕ) : Set X :=
  toMeasurable P (patch G t) ∩ closure (patch G t)

omit [T2Space X] [BorelSpace X] [IsFiniteMeasure P] in
lemma patchSub (G : Code → X) (t : List ℕ) : patch G t ⊆ hull P G t :=
  subset_inter (subset_toMeasurable _ _) subset_closure

omit [T2Space X] [IsFiniteMeasure P] in
lemma hullMeas (G : Code → X) (t : List ℕ) : MeasurableSet (hull P G t) :=
  (measurableSet_toMeasurable _ _).inter isClosed_closure.measurableSet

omit [T2Space X] in
lemma hullDown (G : Code → X) :
    ∀ᵐ x ∂P, ∀ t, x ∈ hull P G t → ∃ j, x ∈ hull P G (j :: t) := by
  apply ae_all_iff.mpr
  intro t
  let S := hull P G t ∩ ⋃ j, hull P G (j :: t)
  have hm : MeasurableSet S := (hullMeas P G t).inter (MeasurableSet.iUnion
    (fun _ => hullMeas P G _))
  have hsub : patch G t ⊆ S := by
    intro x hx
    obtain ⟨i,hi⟩ := patchDown G x t hx
    exact ⟨patchSub P G t hx,mem_iUnion.mpr ⟨i,patchSub P G _ hi⟩⟩
  have hle : P (hull P G t) ≤ P S :=
    (measure_mono inter_subset_left).trans
      ((measure_toMeasurable (μ := P) (patch G t)).le.trans (measure_mono hsub))
  have ha : S =ᵐ[P] hull P G t := ae_eq_of_subset_of_measure_ge
    inter_subset_left hle hm.nullMeasurableSet (measure_ne_top _ _)
  filter_upwards [ha] with x hx
  intro h
  have : x ∈ S := Eq.mpr hx h
  exact mem_iUnion.mp this.2

lemma rangeUniversal (hc : Continuous G) : NullMeasurableSet (range G) P := by
  apply (hullMeas P G []).nullMeasurableSet.congr
  filter_upwards [hullDown P G] with x hx
  apply propext
  constructor
  · intro h
    exact ⟨_,pathMatches (hull P G) hc (fun _ => inter_subset_right) x h hx⟩
  · intro h
    exact patchSub P G [] (by rw [patchRoot]; exact h)

theorem analyticUniversal {S : Set X} (hs : AnalyticSet S) : NullMeasurableSet S P := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f,hf,rfl⟩
  · exact MeasurableSet.empty.nullMeasurableSet
  · exact rangeUniversal P hf

end
end Anchor

/-! ## Selector -/
/-! Borel relations have universally measurable selectors, totalized by an
arbitrary fallback. No measurability assumption on a witness choice is needed. -/
open Set MeasureTheory TopologicalSpace
namespace Anchor
noncomputable section

variable {X H : Type} [MeasurableSpace X] (Z : List ℕ → Set X)
lemma digitMeas (hz : ∀ t, MeasurableSet (Z t)) (t : List ℕ) :
    Measurable (digit Z t) := by
  classical
  apply measurable_find (digitExists Z t)
  intro i
  have h : MeasurableSet {x | ∃ j, x ∈ Z (j :: t)} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion (fun _ => hz _)
  exact (hz _).union h.compl

lemma walkMeas (hz : ∀ t, MeasurableSet (Z t)) (n : ℕ) (t : List ℕ) :
    MeasurableSet {x | walk Z x n = t} := by
  induction n generalizing t with
  | zero =>
    by_cases h : [] = t
    · simp [walk,h]
    · simp [walk,h]
  | succ n ih =>
    cases t with
    | nil => simp [walk]
    | cons i t =>
      have e : {x | walk Z x (n+1) = i :: t} =
          {x | walk Z x n = t} ∩ (digit Z t ⁻¹' {i}) := by
        ext x
        simp only [walk,mem_ofPred_eq,List.cons.injEq,mem_inter_iff,mem_preimage,mem_singleton_iff]
        exact ⟨fun ⟨a,b⟩ => ⟨b,by rw [← b]; exact a⟩,fun ⟨a,b⟩ => ⟨by rw [a]; exact b,a⟩⟩
      rw [e]
      exact (ih t).inter ((digitMeas Z hz t) (measurableSet_singleton _))

lemma pathMeas (hz : ∀ t, MeasurableSet (Z t)) : Measurable (path Z) := by
  apply measurable_pi_lambda
  intro n
  apply measurable_to_countable'
  intro i
  have e : (fun x => path Z x n) ⁻¹' {i} =
      ⋃ t, {x | walk Z x n = t} ∩ (digit Z t ⁻¹' {i}) := by
    ext x
    simp [path]
  rw [e]
  exact MeasurableSet.iUnion fun t =>
    (walkMeas Z hz n t).inter ((digitMeas Z hz t) (measurableSet_singleton _))

section
variable [TopologicalSpace X] [T2Space X] [BorelSpace X] {G : Code → X}
omit [MeasurableSpace X] [T2Space X] [BorelSpace X] in
lemma patchAnalytic (hg : Continuous G) (t : List ℕ) : AnalyticSet (patch G t) := by
  have hm : MeasurableSet {p : Code | PiNat.res p t.length = t} := by
    by_cases h : ∃ p : Code, PiNat.res p t.length = t
    · obtain ⟨p,hp⟩ := h
      convert (PiNat.isOpen_cylinder (fun _ => ℕ) p t.length).measurableSet using 1
      rw [PiNat.cylinder_eq_res,hp]
    · rw [show {p : Code | PiNat.res p t.length = t} = ∅ from eq_empty_iff_forall_notMem.mpr
        (fun p hp => h ⟨p,hp⟩)]
      exact MeasurableSet.empty
  exact hm.analyticSet.image_of_continuous hg

lemma selectorPath (hg : Continuous G) (P : Measure X) [IsFiniteMeasure P] :
    NullMeasurable (path (patch G)) P :=
  pathMeas (X := NullMeasurableSpace X P) (patch G) (fun t =>
    analyticUniversal P (patchAnalytic hg t))
end

def regularRule [MeasurableSpace H] (f : X → H) : Prop :=
  ∀ P : Measure X, IsFiniteMeasure P → NullMeasurable f P

def proj (R : Set (X × H)) := {x | ∃ h, (x,h) ∈ R}

variable [MeasurableSpace H] [StandardBorelSpace X] [StandardBorelSpace H] [Nonempty H]

theorem selectBorel {R : Set (X × H)} (hr : MeasurableSet R) :
    (∀ P : Measure X, IsFiniteMeasure P → NullMeasurableSet (proj R) P) ∧
    ∃ a : X → H, regularRule a ∧ ∀ x ∈ proj R, (x,a x) ∈ R := by
  let _ := upgradeStandardBorel X
  let _ := upgradeStandardBorel H
  have h := hr.analyticSet
  rw [AnalyticSet] at h
  rcases h with rfl | ⟨f,hf,rfl⟩
  · refine ⟨fun _ _ => ?_,fun _ => Classical.arbitrary H,
      fun _ _ => measurable_const.nullMeasurable,?_⟩
    · simp [proj]
    · simp [proj]
  let g := Prod.fst ∘ f
  have hg : Continuous g := hf.fst
  have e : proj (range f) = range g := by
    ext x
    constructor
    · rintro ⟨h,u,hu⟩
      exact ⟨u,congrArg Prod.fst hu⟩
    · rintro ⟨u,rfl⟩
      exact ⟨_,u,rfl⟩
  rw [e]
  refine ⟨fun P _ => rangeUniversal P hg, (Prod.snd ∘ f) ∘ path (patch g),
    fun P _ => hf.snd.measurable.comp_nullMeasurable (selectorPath hg P),?_⟩
  intro x hx
  have hroot : x ∈ patch g [] := by rw [patchRoot]; exact hx
  have eq := pathMatches (patch g) hg (fun _ => subset_closure) x hroot (patchDown g x)
  exact ⟨path (patch g) x,Prod.ext eq rfl⟩

end
end Anchor

/-! ## Argmin -/
/-! Universally measurable minimization of a nonnegative integer score. -/
open Set MeasureTheory TopologicalSpace
open scoped ENNReal
namespace Anchor
noncomputable section

variable {X H : Type} [MeasurableSpace X] [MeasurableSpace H]

lemma chooseMeas (f : ℕ → X → H) (m : X → ℕ) (hf : ∀ i, Measurable (f i))
    (hm : Measurable m) : Measurable (fun x => f (m x) x) := by
  have g : Measurable (fun p : ℕ × X => f p.1 p.2) :=
    measurable_from_prod_countable_right hf
  exact g.comp (hm.prodMk measurable_id)

variable [StandardBorelSpace X] [StandardBorelSpace H] [Nonempty H]

theorem selectScore (u : X × H → ℕ) (hu : Measurable u) :
    ∃ a : X → H, regularRule a ∧ ∀ x i, u (x,a x) ≤ u (x,i) := by
  classical
  let R : ℕ → Set (X × H) := fun n => u ⁻¹' {n}
  have hr : ∀ n, MeasurableSet (R n) := fun n => hu (measurableSet_singleton n)
  have h : ∀ x, ∃ n, x ∈ proj (R n) := fun x =>
    ⟨u (x,Classical.arbitrary H),Classical.arbitrary H,rfl⟩
  let m := fun x => Nat.find (h x)
  choose a ha fits using fun n => (selectBorel (hr n)).2
  refine ⟨fun x => a (m x) x,?_,?_⟩
  · intro P hp
    have hm : @Measurable (NullMeasurableSpace X P) ℕ _ _ m :=
      measurable_find (α := NullMeasurableSpace X P) (p := fun x n => x ∈ proj (R n)) h
        (fun n => (selectBorel (hr n)).1 P hp)
    exact chooseMeas (X := NullMeasurableSpace X P) a m
      (fun i => (ha i P hp).measurable') hm
  · intro x i
    have eq : u (x,a (m x) x) = m x := fits (m x) x (Nat.find_spec (h x))
    exact eq.le.trans (Nat.find_min' (h x) ⟨i,rfl⟩)

variable (F : H → Set X)
def Joint : Prop := MeasurableSet {p : H × X | p.2 ∈ F p.1}

omit [StandardBorelSpace X] [StandardBorelSpace H] [Nonempty H] in
lemma trueMeas (hf : Joint F) (P : Measure X) [IsFiniteMeasure P] :
    Measurable (fun i => P (F i)) := measurable_measure_prodMk_left hf

omit [StandardBorelSpace X] [StandardBorelSpace H] [Nonempty H] in
lemma countMeas (hf : Joint F) (n : ℕ) :
    Measurable (fun p : Word n X × H => count F p.1 p.2) := by
  classical
  let C := fun i : Fin n => fun p : Word n X × H => if p.1 i ∈ F p.2 then 1 else 0
  have hc : ∀ i, Measurable (C i) := by
    intro i
    have hm : Measurable (fun p : Word n X × H => (p.2,p.1 i)) :=
      measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)
    exact Measurable.ite (hm hf) measurable_const measurable_const
  have he : (fun p : Word n X × H => count F p.1 p.2) = fun p => ∑ i, C i p := by
    funext p
    simp [C,Finset.sum_boole,count]
  rw [he]
  exact Finset.univ.measurable_sum (fun i _ => hc i)

def rulesFor : Set (Rule X H) :=
  {A | Minimizes F A ∧ ∀ n, regularRule (A n)}

omit [StandardBorelSpace X] [Nonempty H] in
theorem rulesLegal (hf : Joint F) : Legal F (rulesFor F) := by
  rintro A ⟨opt,reg⟩
  exact ⟨opt,fun P _ _ n =>
    (trueMeas F hf P).comp_aemeasurable (reg n (law P n) inferInstance).aemeasurable⟩

theorem rulesPriority (hf : Joint F) : Priority F (rulesFor F) := by
  classical
  intro P hp r _
  let penalty := fun i => if r < P (F i) then 0 else 1
  let u := fun n (p : Word n X × H) => 2 * count F p.1 p.2 + penalty p.2
  have hu : ∀ n, Measurable (u n) := by
    intro n
    have ht : Measurable penalty := Measurable.ite
      (measurableSet_lt measurable_const (trueMeas F hf P)) measurable_const measurable_const
    exact (measurable_const.mul (countMeas F hf n)).add (ht.comp measurable_snd)
  choose A reg bound using fun n => selectScore (u n) (hu n)
  refine ⟨A,⟨?_,reg⟩,?_⟩
  · intro n w i
    have he := bound n w i
    simp only [u,penalty] at he
    split_ifs at he <;> omega
  · rintro n w ⟨i,fit,high⟩
    have he := bound n w i
    simp only [u,penalty,(countZero F w i).mpr fit,if_pos high] at he
    by_contra hn
    rw [if_neg hn] at he
    omega

end
end Anchor

/-! ## BorelERM -/
/-! The classification without any selection hypothesis. -/
open Set MeasureTheory TopologicalSpace
open scoped ENNReal
namespace Anchor
noncomputable section

variable {X H : Type} [MeasurableSpace X] [MeasurableSpace H]
  [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] (F : H → Set X)

lemma suitableMeas (hf : Joint F) (P : Measure X) [IsFiniteMeasure P]
    (c : ℝ≥0∞) (r : Battery X) : MeasurableSet (suitable P F c r) := by
  unfold suitable
  simp only [Set.ofPred_forall]
  apply MeasurableSet.biInter r.countable_toSet
  intro t _
  have ha : MeasurableSet (area t) := (areaOpen t).measurableSet
  have h : MeasurableSet {p : H × X | p.2 ∈ area t ∩ F p.1} :=
    (ha.preimage measurable_snd).inter hf
  exact measurableSet_le measurable_const (measurable_measure_prodMk_left h)

variable [StandardBorelSpace H] [Nonempty H]

theorem finiteSelection [StandardBorelSpace X] (hf : Joint F) : Selection F := by
  intro P hp c d s r
  let R := {p : (s → X) × H | p.2 ∈ suitable P F c r ∧ ∀ i, p.1 i ∉ F p.2}
  have hr : MeasurableSet R := by
    apply MeasurableSet.inter ((suitableMeas F hf P c r).preimage measurable_snd)
    change MeasurableSet {p : (s → X) × H | ∀ i, p.1 i ∉ F p.2}
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    have hm : Measurable (fun p : (s → X) × H => (p.2,p.1 i)) :=
      measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)
    exact (hm hf).compl
  obtain ⟨mp,g,hg,hfit⟩ := selectBorel hr
  refine ⟨mp _ inferInstance,g,hfit,?_⟩
  intro i
  let f := fun w : Row d X => fun j : s => w j.val
  have hmf : Measurable f := measurable_pi_lambda _ fun j => measurable_pi_apply j.val
  have hg' := (hg ((level P d).map f) inferInstance).aemeasurable.comp_measurable hmf
  exact (hg'.prodMk (measurable_pi_apply i).aemeasurable).nullMeasurable hf

local instance : MetricSpace Bool := TopologicalSpace.metrizableSpaceMetric Bool
variable (h : H → X → Bool)

omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X]
  [StandardBorelSpace H] [Nonempty H] in
lemma jointError (hm : Measurable (fun p : H × X => h p.1 p.2)) : Joint (errorSet h) :=
  (measurableSet_eq_fun (hm.comp (measurable_fst.prodMk measurable_snd.fst))
    measurable_snd.snd).compl

omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X]
  [StandardBorelSpace H] [Nonempty H] in
lemma sliceMeas (hm : Measurable (fun p : H × X => h p.1 p.2)) (i : H) :
    Measurable (h i) := hm.comp (measurable_const.prodMk measurable_id)

variable [IsCompletelyMetrizableSpace X]

theorem borelCriterion (hm : Measurable (fun p : H × X => h p.1 p.2)) :
    Universal (errorSet h) (rulesFor (errorSet h)) ↔ ¬ BinaryPattern h :=
  let m := jointError h hm
  ermCriterion h _ (sliceMeas h hm) (finiteSelection _ m) (rulesLegal _ m) (rulesPriority _ m)

theorem borelDichotomy (hm : Measurable (fun p : H × X => h p.1 p.2)) :
    ¬ Universal (errorSet h) (rulesFor (errorSet h)) ↔
      Extreme (errorSet h) (rulesFor (errorSet h)) :=
  let m := jointError h hm
  worstCase h _ (sliceMeas h hm) (finiteSelection _ m) (rulesLegal _ m) (rulesPriority _ m)

end
end Anchor
