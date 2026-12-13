import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.CantorScheme

/-! ## Boxes -/
/-! Binary duplication on product measure spaces. -/
open Set MeasureTheory Filter
open scoped ENNReal
namespace Anchor
noncomputable section
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def square (S : Set (X × Y)) : Set ((X × X) × Y) :=
  {p | (p.1.1,p.2) ∈ S ∧ (p.1.2,p.2) ∈ S}

lemma squareMeas {S : Set (X × Y)} (h : MeasurableSet S) :
    MeasurableSet (square S) :=
  (h.preimage (measurable_fst.fst.prodMk measurable_snd)).inter
    (h.preimage (measurable_fst.snd.prodMk measurable_snd))

lemma squareNonzero {S : Set (X × Y)} (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : MeasurableSet S)
    (hne : μ.prod ν S ≠ 0) : (μ.prod μ).prod ν (square S) ≠ 0 := by
  intro z
  apply hne
  rw [← Measure.prod_swap (μ := ν) (ν := μ), Measure.map_apply measurable_swap h,
      Measure.measure_prod_null (h.preimage measurable_swap)]
  rw [← Measure.prod_swap (μ := ν) (ν := μ.prod μ),
      Measure.map_apply measurable_swap (squareMeas h),
      Measure.measure_prod_null ((squareMeas h).preimage measurable_swap)] at z
  filter_upwards [z] with y hy
  let A := {x : X | (x,y) ∈ S}
  change (μ.prod μ) (A ×ˢ A) = 0 at hy
  change μ A = 0
  rw [Measure.prod_prod] at hy
  exact (mul_eq_zero.mp hy).elim id id

abbrev Word (n : ℕ) (X : Type) := Fin n → X
abbrev law (μ : Measure X) (n : ℕ) : Measure (Word n X) := Measure.pi (fun _ => μ)

def pick {n : ℕ} (b : Word n Bool) (w : Word n (X × X)) : Word n X :=
  fun i => if b i then (w i).2 else (w i).1

def box {n : ℕ} (S : Set (Word n X)) : Set (Word n (X × X)) :=
  {w | ∀ b, pick b w ∈ S}

lemma boxMeas {n : ℕ} {S : Set (Word n X)} (h : MeasurableSet S) :
    MeasurableSet (box S) := by
  change MeasurableSet {w | ∀ b, pick b w ∈ S}
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro b
  apply h.preimage (f := pick b)
  apply measurable_pi_lambda
  intro i
  unfold pick
  by_cases e : b i = true
  · simp only [e, if_true]
    exact (measurable_pi_apply i).snd
  · simp only [e]
    exact (measurable_pi_apply i).fst

def join {n : ℕ} (p : X × Word n X) : Word (n+1) X :=
  Fin.cons (α := fun _ => X) p.1 p.2

lemma joinMeasure (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving join (μ.prod (law μ n)) (law μ (n+1)) := by
  have h := (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => X)
    (fun _ => μ) 0).symm
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero] at h
  exact h

lemma joinMeas {n : ℕ} : Measurable (join (n := n) (X := X)) := by
  apply measurable_pi_lambda
  intro i
  cases i using Fin.cases with
  | zero => simpa only [join, Fin.cons_zero] using (measurable_fst (α := X) (β := Word n X))
  | succ i => simpa only [join, Fin.cons_succ, Function.comp_def] using
      ((measurable_pi_apply i (X := fun _ : Fin n => X)).comp
        (measurable_snd (α := X) (β := Word n X)))

omit [MeasurableSpace X] in
lemma pick_join {n : ℕ} (a : Bool) (b : Word n Bool)
    (p : X × X) (w : Word n (X × X)) :
    pick (join (a,b)) (join (p,w)) = join ((if a then p.2 else p.1), pick b w) := by
  ext i
  cases i using Fin.cases <;> simp [pick,join]

omit [MeasurableSpace X] in
lemma box_step {n : ℕ} (S : Set (Word (n+1) X)) (p : X × X) :
    Prod.mk p ⁻¹' (join ⁻¹' box S) =
    box (Prod.mk p ⁻¹' square (join ⁻¹' S)) := by
  ext w
  change (∀ c, pick c (join (p,w)) ∈ S) ↔
    ∀ b, join (p.1,pick b w) ∈ S ∧ join (p.2,pick b w) ∈ S
  constructor
  · intro h b
    have e := h (join (false,b))
    have f := h (join (true,b))
    rw [pick_join] at e f
    exact ⟨e,f⟩
  · intro h c
    obtain ⟨a,b,rfl⟩ : ∃ a b, c = join (a,b) := ⟨c 0,Fin.tail c,(Fin.cons_self_tail c).symm⟩
    rw [pick_join]
    cases a
    · exact (h b).1
    · exact (h b).2

theorem boxNonzero (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ}
    {S : Set (Word n X)} (h : MeasurableSet S) (hne : law μ n S ≠ 0) :
    law (μ.prod μ) n (box S) ≠ 0 := by
  induction n with
  | zero =>
      have hm : S = univ := by
        obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hne
        exact eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
      have hb : box S = univ := eq_univ_of_forall fun _ _ => hm.symm ▸ mem_univ _
      rw [hb, measure_univ]
      exact one_ne_zero
  | succ n ih =>
      have a : μ.prod (law μ n) (join ⁻¹' S) ≠ 0 := by
        rw [(joinMeasure μ n).measure_preimage h.nullMeasurableSet]
        exact hne
      have b := squareNonzero μ (law μ n) (h.preimage joinMeas) a
      intro z
      apply b
      rw [Measure.measure_prod_null (squareMeas (h.preimage joinMeas))]
      rw [← (joinMeasure (μ.prod μ) n).measure_preimage (boxMeas h).nullMeasurableSet,
        Measure.measure_prod_null ((boxMeas h).preimage joinMeas)] at z
      filter_upwards [z] with p hp
      change law (μ.prod μ) n (Prod.mk p ⁻¹' (join ⁻¹' box S)) = 0 at hp
      rw [box_step] at hp
      by_contra hlocal
      exact ih ((squareMeas (h.preimage joinMeas)).preimage measurable_prodMk_left) hlocal hp
end
end Anchor

/-! ## Refine -/
/-! Simultaneous positive refinement for all branch transversals. -/
open Set MeasureTheory Filter
open scoped ENNReal
namespace Anchor
noncomputable section

abbrev Addr (d : ℕ) := Word d Bool
abbrev Row (d : ℕ) (X : Type) := Addr d → X
abbrev level {X : Type} [MeasurableSpace X] (μ : Measure X) (d : ℕ) : Measure (Row d X) :=
  Measure.pi (fun _ => μ)

variable {X I J : Type} {d : ℕ}

def child (b : Bool) (i : Addr d) : Addr (d+1) := join (b,i)

@[simp] theorem child_head (b : Bool) (i : Addr d) : child b i 0 = b := by
  simp [child, join]

@[simp] theorem child_tail (b : Bool) (i : Addr d) : Fin.tail (child b i) = i := by
  simp [child, join]

def fork (d : ℕ) : Addr d ⊕ Addr d ≃ Addr (d+1) where
  toFun := Sum.elim (child false) (child true)
  invFun w := if w 0 then Sum.inr (Fin.tail w) else Sum.inl (Fin.tail w)
  left_inv s := by cases s <;> simp
  right_inv w := by
    have t : child (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
    cases e : w 0 <;> simp [e] at t ⊢ <;> exact t

def down (x : Row (d+1) X) (b : Row d Bool) : Row d X := fun i => x (child (b i) i)

def refine (S : Set (Row d X)) : Set (Row (d+1) X) :=
  {x | ∀ b, down x b ∈ S}

def pairRow (x : Row (d+1) X) : Row d (X × X) :=
  fun i => (x (child false i), x (child true i))

def testRow (x : Row d (X × X)) (b : Row d Bool) : Row d X :=
  fun i => if b i then (x i).2 else (x i).1

def allTests (S : Set (Row d X)) : Set (Row d (X × X)) :=
  {x | ∀ b, testRow x b ∈ S}

theorem test_pair (x : Row (d+1) X) (b : Row d Bool) :
    testRow (pairRow x) b = down x b := by
  funext i
  simp only [testRow,pairRow,down]
  cases b i <;> rfl

variable [MeasurableSpace X]

lemma preLaw [Fintype I] [Fintype J] (μ : Measure X) [IsProbabilityMeasure μ] (e : I ≃ J) :
    MeasurePreserving (fun x : J → X => x ∘ e)
      (Measure.pi (fun _ : J => μ)) (Measure.pi (fun _ : I => μ)) :=
  (measurePreserving_piCongrLeft (α := fun _ : J => X) (fun _ => μ) e).symm

lemma pairLaw (μ : Measure X) [IsProbabilityMeasure μ] (d : ℕ) :
    MeasurePreserving (pairRow (d := d)) (level μ (d+1)) (level (μ.prod μ) d) := by
  exact (measurePreserving_arrowProdEquivProdArrow X X (Addr d) (fun _ => μ) (fun _ => μ)).symm.comp
    ((measurePreserving_sumPiEquivProdPi (X := fun _ : Addr d ⊕ Addr d => X)
      (fun _ => μ)).comp (preLaw μ (fork d)))

lemma testMeas {S : Set (Row d X)} (h : MeasurableSet S) : MeasurableSet (allTests S) := by
  unfold allTests
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro b
  apply h.preimage (f := fun x => testRow x b)
  apply measurable_pi_lambda
  intro i
  unfold testRow
  cases e : b i
  · exact (measurable_pi_apply i).fst
  · exact (measurable_pi_apply i).snd

lemma allTestsPos (μ : Measure X) [IsProbabilityMeasure μ] {S : Set (Row d X)}
    (h : MeasurableSet S) (hne : level μ d S ≠ 0) :
    level (μ.prod μ) d (allTests S) ≠ 0 := by
  let e : Fin (Fintype.card (Addr d)) ≃ Addr d := (Fintype.equivFin _).symm
  let T := (fun x : Word _ X => x ∘ e.symm) ⁻¹' S
  have ht : MeasurableSet T := h.preimage (preLaw μ e.symm).measurable
  have hn : law μ _ T ≠ 0 := by
    unfold T
    rw [(preLaw μ e.symm).measure_preimage h.nullMeasurableSet]
    exact hne
  apply ne_of_gt
  have incl : box T ⊆ (fun x : Word _ (X × X) => x ∘ e.symm) ⁻¹' allTests S := by
    intro w hw b
    have m := hw (b ∘ e)
    change pick (b ∘ e) w ∘ e.symm ∈ S at m
    change testRow (w ∘ e.symm) b ∈ S
    convert m using 1
    ext i
    simp [testRow,pick]
  rw [← (preLaw (μ.prod μ) e.symm).measure_preimage (testMeas h).nullMeasurableSet]
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr (boxNonzero μ ht hn)) (measure_mono incl)

theorem refinePos (μ : Measure X) [IsProbabilityMeasure μ] {S : Set (Row d X)}
    (h : MeasurableSet S) (hne : level μ d S ≠ 0) :
    level μ (d+1) (refine S) ≠ 0 := by
  have e : refine S = pairRow ⁻¹' allTests S := by
    ext x
    simp [refine,allTests,test_pair]
  rw [e,(pairLaw μ d).measure_preimage (testMeas h).nullMeasurableSet]
  exact allTestsPos μ h hne
end
end Anchor

/-! ## Shrink -/
/-! Extracting a compact positive cell with fixed colors and separate coordinate projections. -/
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace Anchor
noncomputable section

variable {X I J : Type}

theorem coveredPos [MeasurableSpace X] (μ : Measure X) [Countable J] {S : Set X}
    (h : μ S ≠ 0) (f : J → Set X) (hc : ∀ᵐ x ∂μ, x ∈ S → ∃ j, x ∈ f j) :
    ∃ j, μ (S ∩ f j) ≠ 0 := by
  have incl : S ≤ᵐ[μ] (⋃ j, S ∩ f j) := by
    filter_upwards [hc] with x hx
    intro hx'
    obtain ⟨j,hj⟩ := hx hx'
    exact mem_iUnion.mpr ⟨j,hx',hj⟩
  have hne : μ (⋃ j, S ∩ f j) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr h) (measure_mono_ae incl))
  obtain ⟨j,hj⟩ := exists_measure_pos_of_not_measure_iUnion_null hne
  exact ⟨j,hj.ne'⟩

theorem compactPart [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)
    [μ.InnerRegular] {S : Set X} (h : μ S ≠ 0) (hm : NullMeasurableSet S μ) :
    ∃ K ⊆ S, IsCompact K ∧ μ K ≠ 0 := by
  obtain ⟨B,hB,hbm,he⟩ := hm.exists_measurable_subset_ae_eq
  have hb : μ B ≠ 0 := (measure_congr he).trans_ne h
  obtain ⟨K,hkb,hk,hkp⟩ := hbm.exists_lt_isCompact (pos_iff_ne_zero.mpr hb)
  exact ⟨K,hkb.trans hB,hk,hkp.ne'⟩

variable [MetricSpace X] [Fintype I]

structure Narrow (δ : ℝ) (S : Set (I → X)) : Prop where
  close : ∀ x ∈ S, ∀ y ∈ S, ∀ i, dist (x i) (y i) < δ
  apart : ∀ x ∈ S, ∀ y ∈ S, ∀ i j, i ≠ j → x i ≠ y j

lemma Neighborhood (w : I → X) (hw : Function.Injective w) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set (I → X), IsOpen U ∧ w ∈ U ∧ Narrow δ U := by
  obtain ⟨f,hf,hdis⟩ := (Set.finite_range w).t2_separation
  let V := fun i => f (w i) ∩ Metric.ball (w i) (δ / 2)
  let U := {x : I → X | ∀ i, x i ∈ V i}
  refine ⟨U, ?_, fun i => ⟨(hf _).1,Metric.mem_ball_self (half_pos hδ)⟩, ?_⟩
  · unfold U
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      ((hf _).2.inter Metric.isOpen_ball).preimage (continuous_apply i)
  constructor
  · intro x hx y hy i
    have a := Metric.mem_ball.mp (hx i).2
    have b := Metric.mem_ball.mp (hy i).2
    have k := add_lt_add a b
    rw [add_halves] at k
    exact lt_of_le_of_lt (dist_triangle_right _ _ _) k
  · intro x hx y hy i j hij he
    have dis : Disjoint (f (w i)) (f (w j)) :=
      hdis (mem_range_self i) (mem_range_self j) (hw.ne hij)
    exact Set.disjoint_left.mp dis (hx i).1 (he.symm ▸ (hy j).1)

omit [Fintype I] in
lemma Narrow.shrink {S T : Set (I → X)} {δ : ℝ} (h : Narrow δ S) (inc : T ⊆ S) :
    Narrow δ T :=
  ⟨fun x hx y hy => h.close x (inc hx) y (inc hy),
   fun x hx y hy => h.apart x (inc hx) y (inc hy)⟩

theorem localize [MeasurableSpace X] [OpensMeasurableSpace (I → X)]
    (ν : Measure (I → X)) [ν.InnerRegular] {K : Set (I → X)} (hk : IsCompact K)
    (hp : ν K ≠ 0) (hi : ∀ w ∈ K, Function.Injective w) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L ⊆ K, IsCompact L ∧ ν L ≠ 0 ∧ Narrow δ L := by
  choose U ho hmem hn using fun w : K => Neighborhood w.val (hi w.val w.property) hδ
  obtain ⟨t,hcov⟩ := hk.elim_finite_subcover U ho
    (fun w hw => mem_iUnion.mpr ⟨⟨w,hw⟩, hmem ⟨w,hw⟩⟩)
  have cov : ∀ᵐ w ∂ν, w ∈ K → ∃ j : t, w ∈ U j := by
    apply Eventually.of_forall
    intro w hw
    obtain ⟨j,hjt,hj⟩ := Set.mem_iUnion₂.mp (hcov hw)
    exact ⟨⟨j,hjt⟩,hj⟩
  obtain ⟨j,hj⟩ := coveredPos ν hp (fun i : t => U i) cov
  obtain ⟨L,hL,hc,hp'⟩ := compactPart ν hj
    (hk.measurableSet.inter (ho j).measurableSet).nullMeasurableSet
  exact ⟨L,hL.trans inter_subset_left,hc,hp',(hn j).shrink (hL.trans inter_subset_right)⟩

variable {d : ℕ}

lemma refineClosed {S : Set (Row d X)} (h : IsClosed S) : IsClosed (refine S) := by
  unfold refine
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun b => h.preimage (continuous_pi fun i => continuous_apply (child (b i) i))

theorem route [MeasurableSpace X] [OpensMeasurableSpace (I → X)]
    (ν : Measure (I → X)) [ν.InnerRegular] [Countable J] (f : J → Set (I → X))
    (hm : ∀ j, NullMeasurableSet (f j) ν) (hcov : ∀ᵐ w ∂ν, ∃ j, w ∈ f j)
    (hi : ∀ j w, w ∈ f j → Function.Injective w) {δ : ℝ} (hδ : 0 < δ)
    {T : Set (I → X)} (ht : IsClosed T) (hp : ν T ≠ 0) :
    ∃ j K, K ⊆ T ∧ K ⊆ f j ∧ IsCompact K ∧ ν K ≠ 0 ∧ Narrow δ K := by
  obtain ⟨j,hj⟩ := coveredPos ν hp f (hcov.mono fun _ h _ => h)
  obtain ⟨K,hK,hc,hp'⟩ := compactPart ν hj (ht.measurableSet.nullMeasurableSet.inter (hm j))
  obtain ⟨L,hL,hc',hp'',hn⟩ := localize ν hc hp' (fun w hw => hi j _ (hK hw).2) hδ
  exact ⟨j,L,hL.trans (hK.trans inter_subset_left),hL.trans (hK.trans inter_subset_right),
    hc',hp'',hn⟩

end
end Anchor

/-! ## Fusion -/
/-! Closed fusion: every choice of a branch in every cylinder is simultaneously good. -/
open Set MeasureTheory Filter Topology
namespace Anchor
noncomputable section

abbrev Branch := ℕ → Bool

def stem : (d : ℕ) → Branch → Addr d
  | 0, _ => Fin.elim0
  | d+1, p => child (p d) (stem d p)

lemma stemCont (d : ℕ) : Continuous (stem d) := by
  induction d with
  | zero => exact continuous_const
  | succ d ih =>
      apply continuous_pi
      intro i
      cases i using Fin.cases with
      | zero =>
          simp only [stem,child_head]
          exact continuous_apply d
      | succ j =>
          simp only [stem,child,join,Fin.cons_succ]
          exact (continuous_apply j).comp ih

lemma stemOfLe {d e : ℕ} (h : d ≤ e) {p q : Branch} (h' : stem e p = stem e q) :
    stem d p = stem d q := by
  induction e,h using Nat.le_induction with
  | base => exact h'
  | succ e _ ih =>
      apply ih
      simpa only [stem,child_tail] using congrArg Fin.tail h'

def mesh (d : ℕ) : ℝ := 1 / ((d : ℝ) + 1)
lemma meshPos (d : ℕ) : 0 < mesh d := by unfold mesh; positivity
lemma meshLim : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

structure Tree (X : Type) [MetricSpace X] where
  B : (d : ℕ) → Set (Row d X)
  co : ∀ d, IsCompact (B d)
  ne : ∀ d, (B d).Nonempty
  step : ∀ d, B (d+1) ⊆ refine (B d)
  slim : ∀ d, Narrow (mesh d) (B d)

variable {X : Type} [MetricSpace X] (T : Tree X)

def Tree.cell (p : Branch) (d : ℕ) : Set X := (fun w => w (stem d p)) '' T.B d

lemma Tree.cellCompact (p : Branch) (d : ℕ) : IsCompact (T.cell p d) :=
  (T.co d).image (continuous_apply _)

lemma Tree.cellDecr (p : Branch) (d : ℕ) : T.cell p (d+1) ⊆ T.cell p d := by
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨down w (fun _ => p d),T.step d hw (fun _ => p d),rfl⟩

lemma Tree.existsLeaf (p : Branch) : (⋂ d, T.cell p d).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (T.cell p)
    (T.cellDecr p) (fun d => (T.ne d).image _)
    (T.cellCompact p 0) (fun d => (T.cellCompact p d).isClosed)

def Tree.leaf (p : Branch) := (T.existsLeaf p).choose

lemma Tree.mem (p : Branch) (d : ℕ) : T.leaf p ∈ T.cell p d :=
  mem_iInter.mp (T.existsLeaf p).choose_spec d

lemma Tree.close (p : Branch) (d : ℕ) (w : Row d X) (hw : w ∈ T.B d) :
    dist (w (stem d p)) (T.leaf p) < mesh d := by
  obtain ⟨v,hv,e⟩ := T.mem p d
  rw [← e]
  exact (T.slim d).close w hw v hv _

theorem Tree.cont : Continuous T.leaf := by
  rw [Metric.continuous_iff']
  intro p ε hε
  obtain ⟨d,hd⟩ := exists_nat_one_div_lt hε
  have hn := ((isOpen_discrete {stem d p}).preimage (stemCont d)).mem_nhds
    (x := p) (by rfl)
  filter_upwards [hn] with q hq
  change stem d q = stem d p at hq
  obtain ⟨v,hv,ev⟩ := T.mem q d
  change v (stem d q) = T.leaf q at ev
  rw [← ev,hq]
  exact (T.close p d v hv).trans hd

theorem Tree.inj : Function.Injective T.leaf := by
  intro p q h
  funext n
  have eq : stem (n+1) p = stem (n+1) q := by
    by_contra hne
    obtain ⟨v,hv,ev⟩ := T.mem p (n+1)
    obtain ⟨w,hw,ew⟩ := T.mem q (n+1)
    exact (T.slim (n+1)).apart v hv w hw _ _ hne (ev.trans (h.trans ew.symm))
  simpa only [stem,child_head] using congrFun eq 0

theorem Tree.emb : IsClosedEmbedding T.leaf := T.cont.isClosedEmbedding T.inj

theorem Tree.project {d : ℕ} (p : Row d Branch) (hp : ∀ i, stem d (p i) = i)
    {e : ℕ} (h : d ≤ e) (w : Row e X) (hw : w ∈ T.B e) :
    (fun i => w (stem e (p i))) ∈ T.B d := by
  induction e,h using Nat.le_induction with
  | base => simpa only [hp] using hw
  | succ e he ih =>
      have inj : Function.Injective (fun i => stem e (p i)) := by
        intro i j eq
        simpa only [hp] using stemOfLe he (p := p i) (q := p j) eq
      let b := Function.extend (fun i => stem e (p i)) (fun i => p i e) (fun _ => false)
      have hb : ∀ i, b (stem e (p i)) = p i e :=
        fun i => inj.extend_apply _ _ i
      have hu := ih (down w b) (T.step e hw b)
      simpa only [down,hb,stem] using hu

/-- One common level constraint holds for all simultaneous choices of branches. -/
theorem Tree.transversal {d : ℕ} (p : Row d Branch) (hp : ∀ i, stem d (p i) = i) :
    (fun i => T.leaf (p i)) ∈ T.B d := by
  let u := fun e => (T.ne e).choose
  let g := fun e i => u e (stem e (p i))
  have lim : Tendsto g atTop (𝓝 fun i => T.leaf (p i)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [meshLim.eventually (gt_mem_nhds hε)] with e he
    exact (T.close (p i) e (u e) (T.ne e).choose_spec).trans he
  apply (T.co d).isClosed.mem_of_tendsto lim
  filter_upwards [eventually_ge_atTop d] with e he
  exact T.project p hp he (u e) (T.ne e).choose_spec
end
end Anchor

/-! ## Assemble -/
/-! A countably colored almost-sure property becomes a simultaneous Cantor-space property. -/
open Set MeasureTheory Filter Topology
namespace Anchor
noncomputable section

variable {X : Type} [MetricSpace X] [MeasurableSpace X]
variable {J : ℕ → Type} (μ : Measure X) (A : (d : ℕ) → J d → Set (Row d X))

structure Layer (d : ℕ) where
  w : J d
  S : Set (Row d X)
  sub : S ⊆ A d w
  compact : IsCompact S
  pos : level μ d S ≠ 0
  narrow : Narrow (mesh d) S

variable [IsProbabilityMeasure μ] [∀ d, (level μ d).InnerRegular]
    [∀ d, OpensMeasurableSpace (Row d X)] [∀ d, Countable (J d)]

theorem assemble (m : ∀ d j, NullMeasurableSet (A d j) (level μ d))
    (cov : ∀ d, ∀ᵐ x ∂level μ d, ∃ j, x ∈ A d j)
    (inj : ∀ d j w, w ∈ A d j → Function.Injective w) :
    ∃ T : Tree X, ∀ d, ∃ j, T.B d ⊆ A d j := by
  have select : ∀ d, ∀ U : Set (Row d X), IsClosed U → level μ d U ≠ 0 →
      ∃ L : Layer μ A d, L.S ⊆ U := by
    intro d U hu hp
    obtain ⟨j,K,sub,inc,ck,pk,nk⟩ := route (level μ d) (A d) (m d) (cov d) (inj d)
      (meshPos d) hu hp
    exact ⟨⟨j,K,inc,ck,pk,nk⟩,sub⟩
  obtain ⟨base,_⟩ := select 0 univ isClosed_univ (by rw [measure_univ]; exact one_ne_zero)
  have next : ∀ d, ∀ L : Layer μ A d, ∃ M : Layer μ A (d+1), M.S ⊆ refine L.S :=
    fun d L => select (d+1) (refine L.S) (refineClosed L.compact.isClosed)
      (refinePos μ L.compact.measurableSet L.pos)
  let layers : ∀ d, Layer μ A d :=
    Nat.rec (motive := fun d => Layer μ A d) base fun d L => (next d L).choose
  let T : Tree X := {
    B := fun d => (layers d).S
    co := fun d => (layers d).compact
    ne := fun d => nonempty_of_measure_ne_zero (layers d).pos
    step := fun d => (next d (layers d)).choose_spec
    slim := fun d => (layers d).narrow }
  exact ⟨T, fun d => ⟨(layers d).w,(layers d).sub⟩⟩

theorem colorFusion (m : ∀ d j, NullMeasurableSet (A d j) (level μ d))
    (cov : ∀ d, ∀ᵐ x ∂level μ d, ∃ j, x ∈ A d j)
    (inj : ∀ d j w, w ∈ A d j → Function.Injective w) :
    ∃ f : Branch → X, IsClosedEmbedding f ∧
      ∀ d, ∃ j, ∀ p : Row d Branch, (∀ i, stem d (p i) = i) → (fun i => f (p i)) ∈ A d j := by
  obtain ⟨T,sub⟩ := assemble μ A m cov inj
  refine ⟨T.leaf,T.emb,?_⟩
  intro d
  obtain ⟨j,hj⟩ := sub d
  exact ⟨j, fun p hp => hj (T.transversal p hp)⟩
end
end Anchor

/-! ## Templates -/
/-! Anchor templates ignore all unseen points; one index suffices on entire cylinders. -/
open Set MeasureTheory Filter Topology
namespace Anchor
noncomputable section

abbrev Template (X : Type) :=
  (d : ℕ) → (s : Finset (Addr d)) → ℕ → (s → X) → Set X

variable {X : Type} {d : ℕ} (T : Template X)

def passes (d : ℕ) (s : Finset (Addr d)) (j : ℕ) : Set (Row d X) :=
  {w | s.Nonempty → ∀ i, w i ∈ T d s j (fun u => w u.val) ↔ i ∈ s}

abbrev Plan (d : ℕ) := Finset (Addr d) → ℕ
def goodRow (d : ℕ) (q : Plan d) : Set (Row d X) :=
  ⋂ s, passes T d s (q s)

lemma goodInjective (d : ℕ) (q : Plan d) (w : Row d X) (hw : w ∈ goodRow T d q) :
    Function.Injective w := by
  intro i j he
  have hp := mem_iInter.mp hw {i} (Finset.singleton_nonempty _)
  have h := (hp i).mpr (Finset.mem_singleton_self _)
  rw [he] at h
  exact (Finset.mem_singleton.mp ((hp j).mp h)).symm

lemma stemPrefix (p q : Branch) (h : ∀ i < d, p i = q i) : stem d p = stem d q := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [stem,h d d.lt_succ_self,ih (fun i hi => h i (by omega))]

lemma stemSurj (d : ℕ) : Function.Surjective (stem d) := by
  induction d with
  | zero => exact fun _ => ⟨fun _ => false,Subsingleton.elim _ _⟩
  | succ d ih =>
      intro i
      obtain ⟨p,hp⟩ := ih (Fin.tail i)
      let q := Function.update p d (i 0)
      have hq : stem d q = stem d p :=
        stemPrefix q p (fun j hj => Function.update_of_ne hj.ne _ _)
      refine ⟨q, ?_⟩
      have h0 : q d = i 0 := Function.update_self _ _ _
      rw [stem,h0,hq,hp]
      exact Fin.cons_self_tail i

def representative (i : Addr d) := (stemSurj d i).choose
@[simp] lemma stemRepr (i : Addr d) : stem d (representative i) = i :=
  (stemSurj d i).choose_spec

def fill (s : Finset (Addr d)) (a : s → Branch) (r : Row d Branch) : Row d Branch :=
  fun i => if h : i ∈ s then a ⟨i,h⟩ else r i

@[simp] lemma fillAnchor (s : Finset (Addr d)) (a : s → Branch) (r : Row d Branch)
    (u : s) : fill s a r u.val = a u := by simp [fill]

lemma stemFill (s : Finset (Addr d)) {a : s → Branch}
    (ha : ∀ u, stem d (a u) = u.val) {r : Row d Branch} (hr : ∀ i, stem d (r i) = i) :
    ∀ i, stem d (fill s a r i) = i := by
  intro i
  unfold fill
  split
  · exact ha _
  · exact hr _

def Witness (f : Branch → X) (d : ℕ) (s : Finset (Addr d)) (j : ℕ) : Prop :=
  ∀ a : s → Branch, (∀ u, stem d (a u) = u.val) →
    let B := T d s j (fun u => f (a u))
    (∀ u, f (a u) ∈ B) ∧ (∀ p, stem d p ∉ s → f p ∉ B)

lemma allCylinders {f : Branch → X} (q : Plan d)
    (h : ∀ p : Row d Branch, (∀ i, stem d (p i) = i) → (fun i => f (p i)) ∈ goodRow T d q)
    (s : Finset (Addr d)) (hs : s.Nonempty) : Witness T f d s (q s) := by
  intro a ha
  have test : ∀ r : Row d Branch, (∀ i, stem d (r i) = i) →
      ∀ i, f (fill s a r i) ∈ T d s (q s) (fun u => f (a u)) ↔ i ∈ s := by
    intro r hr
    have k := mem_iInter.mp (h (fill s a r) (stemFill s ha hr)) s hs
    simpa only [fillAnchor] using k
  constructor
  · intro u
    simpa only [fillAnchor] using (test representative stemRepr u.val).mpr u.property
  · intro p hp
    let r := Function.update (representative (d := d)) (stem d p) p
    have hr : ∀ i, stem d (r i) = i := by
      intro i
      by_cases e : i = stem d p
      · simp [r,e]
      · simp [r,e]
    have hno := (test r hr (stem d p)).not.mpr hp
    simpa [fill,r,hp] using hno

variable [MetricSpace X] [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [∀ d, (level μ d).InnerRegular]
    [∀ d, OpensMeasurableSpace (Row d X)]

theorem extract (m : ∀ d s j, NullMeasurableSet (passes T d s j) (level μ d))
    (h : ∀ d s, ∀ᵐ w ∂level μ d, ∃ j, w ∈ passes T d s j) :
    ∃ f : Branch → X, IsClosedEmbedding f ∧
      ∀ d, ∀ s : Finset (Addr d), s.Nonempty → ∃ j, Witness T f d s j := by
  have m' : ∀ d q, NullMeasurableSet (goodRow T d q) (level μ d) :=
    fun d q => NullMeasurableSet.iInter fun s => m d s (q s)
  have h' : ∀ d, ∀ᵐ w ∂level μ d, ∃ q, w ∈ goodRow T d q := by
    intro d
    filter_upwards [ae_all_iff.mpr (h d)] with w hw
    choose q hq using hw
    exact ⟨q,mem_iInter.mpr hq⟩
  obtain ⟨f,hf,good⟩ := colorFusion μ (goodRow T) m' h' (goodInjective T)
  refine ⟨f,hf,?_⟩
  intro d s hs
  obtain ⟨q,hq⟩ := good d
  exact ⟨q s,allCylinders T q hq s hs⟩
end
end Anchor
