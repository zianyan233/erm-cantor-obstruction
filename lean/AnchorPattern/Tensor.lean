import AnchorPattern.Charges
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import AnchorPattern.Fusion

/-! ## Tensor -/
/-! A simultaneous finite-test property forces coverage of almost all outsider tuples. -/
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace Anchor
noncomputable section
variable {X H : Type} [MeasurableSpace X]

lemma finiteJoin (μ : Measure X) [IsFiniteMeasure μ] (n : ℕ) :
    MeasurePreserving join (μ.prod (law μ n)) (law μ (n+1)) := by
  have h := (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => X)
    (fun _ => μ) 0).symm
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero] at h
  exact h

theorem lawMono {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≤ ν) (n : ℕ) : law μ n ≤ law ν n := by
  induction n with
  | zero =>
      let p : Word 0 X := Fin.elim0
      unfold law
      rw [Measure.pi_of_empty _ p,Measure.pi_of_empty _ p]
  | succ n ih =>
      rw [← (finiteJoin μ n).map_eq,← (finiteJoin ν n).map_eq]
      exact Measure.map_mono (Measure.prod_mono h ih) joinMeas

lemma lawScale (μ : Measure X) [IsFiniteMeasure μ] {c : ℝ≥0∞} (hc : c ≠ ∞) (n : ℕ) :
    law (c • μ) n = c ^ n • law μ n := by
  have : IsFiniteMeasure (c • μ) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (measure_lt_top μ _)⟩
  apply Measure.pi_eq
  intro E _
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp_rw [Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

variable (P : Measure X) [IsProbabilityMeasure P] (F : H → Set X) (U : Ultrafilter H)

def allMiss (n : ℕ) (h : H) : Set (Word n X) := univ.pi (fun _ => F h)

theorem tensorLimit (hm : ∀ h, MeasurableSet (F h)) {ν : Measure X} [IsFiniteMeasure ν]
    (base : ∀ E, MeasurableSet E → Tendsto (fun h => P (E ∩ F h)) (U : Filter H) (𝓝 (ν E)))
    (n : ℕ) (W : Set (Word n X)) (hw : MeasurableSet W) :
    Tendsto (fun h => law P n (W ∩ allMiss F n h)) (U : Filter H) (𝓝 (law ν n W)) := by
  obtain ⟨M,_,lim⟩ := control (law P n) (allMiss F n) U
    (fun h => MeasurableSet.univ_pi (fun _ => hm h))
  have eq : law ν n = M := by
    apply Measure.pi_eq
    intro E he
    have t := lim _ (MeasurableSet.univ_pi he)
    simp_rw [allMiss, ← Set.pi_inter_distrib,Measure.pi_pi] at t
    have r := ENNReal.tendsto_finsetProd_of_ne_top
      (f := fun i h => P (E i ∩ F h)) Finset.univ
      (fun i _ => base (E i) (he i)) (fun i _ => measure_ne_top ν (E i))
    exact tendsto_nhds_unique t r
  rw [eq]
  exact lim W hw

theorem tensorCover (hm : ∀ h, MeasurableSet (F h)) {c : ℝ≥0∞} (hc : 0 < c)
    (h : ∀ E, MeasurableSet E → P E ≠ 0 →
      ∀ᶠ i in (U : Filter H), c * P E < P (E ∩ F i))
    (n : ℕ) {W : Set (Word n X)} (hw : MeasurableSet W) (hp : law P n W ≠ 0) :
    ∃ i, law P n (W ∩ allMiss F n i) ≠ 0 := by
  obtain ⟨ν,dom,lim⟩ := control P F U hm
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_of_le P dom
  have lo : c • P ≤ ν := by
    apply Measure.le_iff.mpr
    intro E he
    rw [Measure.smul_apply,smul_eq_mul]
    by_cases e : P E = 0
    · rw [e,mul_zero]; exact zero_le
    exact ge_of_tendsto (lim E he) ((h E he e).mono fun _ hi => hi.le)
  have fin := isFiniteMeasure_of_le ν lo
  have ct : c ≠ ∞ := by
    have a := measure_ne_top (c • P) univ
    simpa using a
  have low := lawMono lo n W
  rw [lawScale P ct,Measure.smul_apply,smul_eq_mul] at low
  have pos : 0 < law ν n W :=
    lt_of_lt_of_le (pos_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero n hc.ne') hp)) low
  obtain ⟨i,hi⟩ := ((tensorLimit P F U hm lim n W hw).eventually (lt_mem_nhds pos)).exists
  exact ⟨i,ne_of_gt hi⟩

theorem almostEveryMiss [Countable H] (hm : ∀ h, MeasurableSet (F h))
    {c : ℝ≥0∞} (hc : 0 < c)
    (h : ∀ E, MeasurableSet E → P E ≠ 0 →
      ∀ᶠ i in (U : Filter H), c * P E < P (E ∩ F i))
    (n : ℕ) : ∀ᵐ w ∂law P n, ∃ i, ∀ j, w j ∈ F i := by
  let W : Set (Word n X) := (⋃ i, allMiss F n i)ᶜ
  have hm' : MeasurableSet W :=
    (MeasurableSet.iUnion fun i => MeasurableSet.univ_pi (fun _ => hm i)).compl
  have z : law P n W = 0 := by
    by_contra hp
    obtain ⟨i,hi⟩ := tensorCover P F U hm hc h n hm' hp
    have eq : W ∩ allMiss F n i = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ hx => hx.1 (mem_iUnion.mpr ⟨i,hx.2⟩))
    exact hi (by rw [eq,measure_empty])
  rw [ae_iff]
  apply measure_mono_null _ z
  intro w hw e
  obtain ⟨i,hi⟩ := mem_iUnion.mp e
  exact hw ⟨i,fun j => hi j (mem_univ _)⟩
end
end Anchor

/-! ## Basis -/
/-! A countable family of tests suffices on Polish inputs. -/
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal
namespace Anchor
noncomputable section
variable {X : Type} [MetricSpace X] [SecondCountableTopology X]

abbrev Test (X : Type) [MetricSpace X] [SecondCountableTopology X] :=
  Finset (countableBasis X)
abbrev Battery (X : Type) [MetricSpace X] [SecondCountableTopology X] := Finset (Test X)

def area (t : Test X) : Set X := ⋃ i ∈ t, i.val

lemma areaOpen (t : Test X) : IsOpen (area t) :=
  isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_of_mem_countableBasis i.property

lemma betweenAreas {K V : Set X} (hk : IsCompact K) (hV : IsOpen V) (inc : K ⊆ V) :
    ∃ t : Test X, K ⊆ area t ∧ area t ⊆ V := by
  classical
  let B := {i : countableBasis X | i.val ⊆ V}
  have cov : K ⊆ ⋃ i ∈ B, i.val := by
    intro x hx
    obtain ⟨b,hb,xb,bs⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open (inc hx) hV
    exact mem_iUnion₂.mpr ⟨⟨b,hb⟩,bs,xb⟩
  obtain ⟨D,hD,fin,kd⟩ := hk.elim_finite_subcover_image
    (c := fun i : countableBasis X => i.val)
    (fun i _ => isOpen_of_mem_countableBasis i.property) cov
  refine ⟨fin.toFinset,?_,?_⟩
  · simpa only [area,fin.mem_toFinset] using kd
  · intro x hx
    obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp hx
    exact hD (fin.mem_toFinset.mp hi) xi

variable [MeasurableSpace X] [BorelSpace X] [IsCompletelyMetrizableSpace X]

theorem compareAreas (ν δ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure δ]
    (h : ∀ t : Test X, δ (area t) ≤ ν (area t)) : δ ≤ ν := by
  apply Measure.le_iff.mpr
  intro E he
  by_contra! lt
  obtain ⟨V,inc,hop,hl⟩ := E.exists_isOpen_lt_of_lt (δ E) lt
  obtain ⟨K,ke,hk,ht⟩ := he.exists_lt_isCompact hl
  obtain ⟨t,hi,ho⟩ := betweenAreas hk hop (ke.trans inc)
  exact ht.not_ge ((measure_mono hi).trans ((h t).trans (measure_mono ho)))

variable (P : Measure X) [IsProbabilityMeasure P]
  (F : Battery X → Set X) {c : ℝ≥0∞}

theorem meetTests (hm : ∀ r, MeasurableSet (F r)) (hc : 0 < c) (cf : c ≠ ∞)
    (ht : ∀ r, ∀ t ∈ r, c * P (area t) ≤ P (area t ∩ F r))
    (n : ℕ) : ∀ᵐ w ∂law P n, ∃ r, ∀ j, w j ∈ F r := by
  classical
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter (Battery X))
  obtain ⟨ν,dom,lim⟩ := control P F U hm
  have hfin := isFiniteMeasure_of_le P dom
  have : IsFiniteMeasure (c • P) :=
    ⟨by rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]; exact lt_top_iff_ne_top.mpr cf⟩
  have low : c • P ≤ ν := by
    apply compareAreas
    intro t
    apply ge_of_tendsto (lim _ (areaOpen t).measurableSet)
    have mem : ∀ᶠ r in (U : Filter (Battery X)), ({t} : Battery X) ≤ r :=
      (eventually_ge_atTop ({t} : Battery X)).filter_mono hU
    filter_upwards [mem] with r hr
    exact ht r t (hr (Finset.mem_singleton_self _))
  obtain ⟨b,hb,bc⟩ := exists_between hc
  apply almostEveryMiss P F U hm hb _ n
  intro E he hn
  have l : b * P E < ν E :=
    (ENNReal.mul_lt_mul_left hn (measure_ne_top P E) bc).trans_le (low E)
  exact (lim E he).eventually (lt_mem_nhds l)

end
end Anchor

/-! ## Pool -/
/-! From countable anchor selectors for finite lists of tests to a single Cantor witness. -/
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal
namespace Anchor
noncomputable section

lemma aePair {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} {ν : Measure Z} [SFinite ν] {A : Set (Y × Z)}
    (hm : NullMeasurableSet A (μ.prod ν))
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, (x,y) ∈ A) : ∀ᵐ z ∂μ.prod ν, z ∈ A := by
  obtain ⟨B,sub,hb,he⟩ := hm.exists_measurable_subset_ae_eq
  suffices ∀ᵐ z ∂μ.prod ν, z ∈ B from this.mono fun _ hz => sub hz
  apply (Measure.ae_prod_mem_iff_ae_ae_mem hb).mpr
  have heq : ∀ᵐ z ∂μ.prod ν, (z ∈ B ↔ z ∈ A) :=
    he.mono fun _ e => iff_of_eq e
  filter_upwards [h, Measure.ae_ae_of_ae_prod heq] with x hx h'
  filter_upwards [hx,h'] with y hy h''
  exact h''.mpr hy

lemma pullAe {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} {ν : Measure Z} {f : Y → Z}
    (h : MeasurePreserving f μ ν) {p : Z → Prop} (a : ∀ᵐ z ∂ν, p z) :
    ∀ᵐ y ∂μ, p (f y) := h.preimage_null a

variable {X : Type} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [IsCompletelyMetrizableSpace X]
  (P : Measure X) [IsProbabilityMeasure P] (T : Template X)
  {c : ℝ≥0∞}

abbrev productOn (I : Type) [Fintype I] : Measure (I → X) := Measure.pi (fun _ => P)

/-- For almost every tuple of anchors, every finite collection of basic tests
has a template index that fits the anchors and misses a fixed fraction of each test. -/
def Pool (c : ℝ≥0∞) (d : ℕ) (s : Finset (Addr d)) : Prop :=
  s.Nonempty → ∀ᵐ a ∂productOn P s, ∀ r : Battery X, ∃ j : ℕ,
    (∀ i : s, a i ∈ T d s j a) ∧ MeasurableSet (T d s j a) ∧
    ∀ t ∈ r, c * P (area t) ≤ P (area t ∩ (T d s j a)ᶜ)

theorem missOutside {I : Type} [Fintype I] (F : Battery X → Set X)
    (hm : ∀ r, MeasurableSet (F r)) (hc : 0 < c) (cf : c ≠ ∞)
    (ht : ∀ r, ∀ t ∈ r, c * P (area t) ≤ P (area t ∩ F r)) :
    ∀ᵐ w ∂productOn P I, ∃ r, ∀ j, w j ∈ F r := by
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin _).symm
  have a := pullAe (preLaw P e) (meetTests P F hm hc cf ht (Fintype.card I))
  filter_upwards [a] with w hw
  obtain ⟨r,hr⟩ := hw
  refine ⟨r,fun j => ?_⟩
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hr (e.symm j)

theorem passPool (hc : 0 < c) (cf : c ≠ ∞) {d : ℕ} (s : Finset (Addr d))
    (m : ∀ j, NullMeasurableSet (passes T d s j) (level P d)) (ht : Pool P T c d s) :
    ∀ᵐ w ∂level P d, ∃ j, w ∈ passes T d s j := by
  by_cases hs : s.Nonempty
  case neg => exact Eventually.of_forall (fun _ => ⟨0,fun h => False.elim (hs h)⟩)
  let O := {i : Addr d // i ∉ s}
  let e : Row d X ≃ᵐ (s → X) × (O → X) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ => X) (fun i => i ∈ s)
  have elaw : MeasurePreserving e (level P d) ((productOn P s).prod (productOn P O)) := by
    convert! measurePreserving_piEquivPiSubtypeProd (α := fun _ : Addr d => X) (fun _ => P) (fun i => i ∈ s) using 2
    all_goals (congr 1; apply Subsingleton.elim)
  let S := ⋃ j, passes T d s j
  have sm : NullMeasurableSet S (level P d) := NullMeasurableSet.iUnion m
  have good : ∀ᵐ z ∂(productOn P s).prod (productOn P O), z ∈ e.symm ⁻¹' S := by
    apply aePair (sm.preimage (elaw.symm.quasiMeasurePreserving))
    filter_upwards [ht hs] with a ha
    choose j fit meas tests using ha
    let F := fun r => (T d s (j r) a)ᶜ
    have ho := missOutside P (I := O) F (fun r => (meas r).compl) hc cf tests
    filter_upwards [ho] with v hv
    obtain ⟨r,hr⟩ := hv
    let w := e.symm (a,v)
    have aw : (fun i : s => w i.val) = a := congrArg Prod.fst (e.apply_symm_apply (a,v))
    have vw : (fun i : O => w i.val) = v := congrArg Prod.snd (e.apply_symm_apply (a,v))
    change w ∈ S
    apply mem_iUnion.mpr
    refine ⟨j r,?_⟩
    intro _ i
    rw [aw]
    by_cases hi : i ∈ s
    · have hwi : w i = a ⟨i,hi⟩ := congrFun aw ⟨i,hi⟩
      rw [hwi]
      exact iff_of_true (fit r ⟨i,hi⟩) hi
    · have hwi : w i = v ⟨i,hi⟩ := congrFun vw ⟨i,hi⟩
      rw [hwi]
      exact iff_of_false (hr ⟨i,hi⟩) hi
  filter_upwards [pullAe elaw good] with w hw
  exact mem_iUnion.mp (by simpa only [mem_preimage,MeasurableEquiv.symm_apply_apply] using hw)

theorem cantorFromPools (hc : 0 < c) (cf : c ≠ ∞)
    (m : ∀ d s j, NullMeasurableSet (passes T d s j) (level P d))
    (h : ∀ d s, Pool P T c d s) :
    ∃ f : Branch → X, IsClosedEmbedding f ∧
      ∀ d, ∀ s : Finset (Addr d), s.Nonempty → ∃ j, Witness T f d s j :=
  extract T P m fun d s => passPool P T hc cf s (m d s) (h d s)
end
end Anchor

/-! ## Lift -/
/-! From finite tests to anchor templates. The selector hypothesis only concerns finite
feasibility relations and their evaluation, not learning rates or Cantor sets. -/
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal
namespace Anchor
noncomputable section

variable {X H : Type} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] (P : Measure X) (F : H → Set X) (c : ℝ≥0∞)

def suitable (r : Battery X) : Set H :=
  {h | ∀ t ∈ r, c * P (area t) ≤ P (area t ∩ F h)}

def possible {I : Type} (B : Set H) : Set (I → X) :=
  {a | ∃ i ∈ B, ∀ j, a j ∉ F i}

variable [IsProbabilityMeasure P]

theorem testMass (h : pressure P F c univ) (r : Battery X)
    {I : Type} [Fintype I] [Nonempty I] :
    productOn P I (possible F (suitable P F c r)) = 1 := by
  classical
  let D := r.filter (fun t => P (area t) ≠ 0)
  let e : Fin (Fintype.card D) ≃ D := (Fintype.equivFin _).symm
  let E := fun i => area (e i).val
  have he : ∀ i, P (E i) ≠ 0 :=
    fun i => (Finset.mem_filter.mp (e i).property).2
  have hp := h _ E (fun _ => (areaOpen _).measurableSet) (fun _ => subset_univ _)
    he (Fintype.card I) Fintype.card_pos
  let f : I ≃ Fin (Fintype.card I) := Fintype.equivFin _
  apply le_antisymm prob_le_one
  rw [← hp]
  apply le_trans _ ((preLaw P f).measure_preimage_le _)
  apply measure_mono
  rintro w ⟨i,ok,fit⟩
  refine ⟨i,?_,fun j => fit (f j)⟩
  intro t ht
  by_cases z : P (area t) = 0
  · rw [z,mul_zero]; exact zero_le
  let v : D := ⟨t,Finset.mem_filter.mpr ⟨ht,z⟩⟩
  have hh := (ok (e.symm v)).le
  simpa only [E, Equiv.apply_symm_apply,v] using hh

omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] in
lemma pressureSmall (ht : pressure P F c univ) : c ≠ ∞ := by
  have p := oneTest F P ht 1 (by decide)
  obtain ⟨_,i,hi,_⟩ := nonempty_of_measure_ne_zero (show prob P F {h | c ≤ P (F h)} 1 ≠ 0
    from p.trans_ne one_ne_zero)
  exact ne_of_lt (lt_of_le_of_lt hi (measure_lt_top P (F i)))

/-- A selection for finite feasibility, for each battery and anchor set. -/
def Selectable : Prop :=
  ∀ d (s : Finset (Addr d)) (r : Battery X),
    NullMeasurableSet (possible F (suitable P F c r)) (productOn P s) ∧
    ∃ g : (s → X) → H,
      (∀ a ∈ possible F (suitable P F c r), g a ∈ suitable P F c r ∧ ∀ i, a i ∉ F (g a)) ∧
      ∀ i, NullMeasurableSet {w : Row d X | w i ∈ F (g (fun u => w u.val))} (level P d)

omit [IsProbabilityMeasure P] [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] in
lemma coatedMeas {d : ℕ} (s : Finset (Addr d)) (S : Set X) (hs : MeasurableSet S)
    (g : (s → X) → H)
    (hm : ∀ i, NullMeasurableSet {w : Row d X | w i ∈ F (g (fun u => w u.val))} (level P d)) :
    NullMeasurableSet {w : Row d X | s.Nonempty → ∀ i,
      w i ∈ (F (g (fun u => w u.val)) ∪ Sᶜ)ᶜ ↔ i ∈ s} (level P d) := by
  by_cases ns : s.Nonempty
  case neg => simp [ns]
  simp only [ns,true_implies,Set.ofPred_forall]
  apply NullMeasurableSet.iInter
  intro i
  have h := ((hm i).union
    ((hs.compl.preimage (measurable_pi_apply i)).nullMeasurableSet)).compl
  by_cases hi : i ∈ s
  · simp only [hi,iff_true]
    exact h
  · simp only [hi,iff_false]
    exact h.compl

theorem lift (hm : ∀ i, MeasurableSet (F i)) (ht : pressure P F c univ)
    (sel : Selectable P F c) (S : Set X) (hs : MeasurableSet S) (hs' : P Sᶜ = 0) :
    ∃ T : Template X, (∀ d s j a, ∃ i, T d s j a = (F i ∪ Sᶜ)ᶜ) ∧
      (∀ d s j, NullMeasurableSet (passes T d s j) (level P d)) ∧ ∀ d s, Pool P T c d s := by
  obtain ⟨tag,onto⟩ := exists_surjective_nat (Battery X)
  choose g fit good using fun d s r => (sel d s r).2
  let T : Template X := fun d s j a => (F (g d s (tag j) a) ∪ Sᶜ)ᶜ
  refine ⟨T,fun d s j a => ⟨g d s (tag j) a,rfl⟩,
    fun d s j => coatedMeas P F s S hs _ (good d s (tag j)),?_⟩
  intro d s hne
  have : Nonempty s := hne.coe_sort
  have can : ∀ᵐ a ∂productOn P s, ∀ r, a ∈ possible F (suitable P F c r) := by
    apply ae_all_iff.mpr
    intro r
    have h0 := prob_compl_eq_one_sub₀ (sel d s r).1
    rw [testMass P F c ht r,tsub_self] at h0
    exact h0
  have inside : ∀ᵐ a ∂productOn P s, ∀ i, a i ∈ S := by
    apply ae_all_iff.mpr
    intro i
    exact Measure.pi_eval_preimage_null (fun _ : s => P) (i := i) hs'
  filter_upwards [can,inside] with a ha ha'
  intro r
  obtain ⟨j,rfl⟩ := onto r
  obtain ⟨ok,hit⟩ := fit d s (tag j) a (ha _)
  refine ⟨j,fun i hx => hx.elim (hit i) (fun t => t (ha' i)),?_,?_⟩
  · exact ((hm _).union hs.compl).compl
  · intro t ht'
    apply (ok t ht').trans
    apply measure_mono
    unfold T
    rw [compl_compl]
    exact inter_subset_inter_right _ subset_union_left
end
end Anchor
