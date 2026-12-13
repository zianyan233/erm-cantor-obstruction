import AnchorPattern.Selectors

/-! ## Charts -/
/-! A maximal measurable domain for fitting a restricted family, on arbitrary
measurable spaces, without any parameter regularity. -/
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace Anchor
noncomputable section

variable {X H : Type} [MeasurableSpace X] [MeasurableSpace H]

lemma regularPull {Y : Type} [MeasurableSpace Y] {f : X → H} (hf : regularRule f)
    {g : Y → X} (hg : Measurable g) : regularRule (f ∘ g) := by
  intro P hp S hs
  exact (hf (P.map g) inferInstance hs).preimage (hg.quasiMeasurePreserving P)

lemma regularGlue (f : ℕ → X → H) (a : X → ℕ) (hf : ∀ i, regularRule (f i))
    (ha : Measurable a) : regularRule (fun x => f (a x) x) := by
  intro P hp
  exact chooseMeas (X := NullMeasurableSpace X P) f a
    (fun i => (hf i P hp).measurable') (ha.nullMeasurable (μ := P)).measurable'

lemma firstHit (S : ℕ → Set X) (hs : ∀ i, MeasurableSet (S i)) :
    ∃ m : X → ℕ, Measurable m ∧ ∀ x ∈ ⋃ i, S i, x ∈ S (m x) := by
  classical
  have h : ∀ x, ∃ i, x ∈ S i ∨ ¬ ∃ j, x ∈ S j := by
    intro x
    by_cases k : ∃ j, x ∈ S j
    · exact ⟨_, Or.inl k.choose_spec⟩
    · exact ⟨0, Or.inr k⟩
  refine ⟨fun x => Nat.find (h x), measurable_find h ?_,?_⟩
  · intro i
    have e : MeasurableSet {x | ∃ j, x ∈ S j} := by
      simp only [Set.ofPred_exists]; exact MeasurableSet.iUnion hs
    exact (hs i).union e.compl
  · intro x hx
    exact (Nat.find_spec (h x)).resolve_right (not_not.mpr (mem_iUnion.mp hx))

variable (F : H → Set X) (B : Set H) {k : ℕ}
def Chart (D : Set (Word k X)) : Prop :=
  MeasurableSet D ∧ ∃ f : Word k X → H, regularRule f ∧
    ∀ w ∈ D, f w ∈ B ∧ ∀ j, w j ∉ F (f w)

theorem chartUnion (D : ℕ → Set (Word k X)) (hd : ∀ i, Chart F B (D i)) :
    Chart F B (⋃ i, D i) := by
  choose f hf hd' using fun i => (hd i).2
  obtain ⟨m,hm,hx⟩ := firstHit D (fun i => (hd i).1)
  exact ⟨MeasurableSet.iUnion (fun i => (hd i).1),_,regularGlue f m hf hm,
    fun w hw => hd' (m w) w (hx w hw)⟩

lemma chartPair {D E : Set (Word k X)} (hd : Chart F B D) (he : Chart F B E) :
    Chart F B (D ∪ E) := by
  let U := fun i : ℕ => if i = 0 then D else E
  have eq : (⋃ i, U i) = D ∪ E := by
    ext w
    constructor
    · intro hw
      obtain ⟨i,hi⟩ := mem_iUnion.mp hw
      by_cases e : i = 0
      · exact Or.inl (by simpa [U,e] using hi)
      · exact Or.inr (by simpa [U,e] using hi)
    · rintro (h | h)
      · exact mem_iUnion.mpr ⟨0,h⟩
      · exact mem_iUnion.mpr ⟨1,h⟩
  rw [← eq]
  apply chartUnion
  intro i
  unfold U
  split <;> assumption

variable (P : Measure X) [IsProbabilityMeasure P] [Nonempty H]

theorem maximalChart (k : ℕ) :
    ∃ D : Set (Word k X), Chart F B D ∧ ∀ E, Chart F B E → E ≤ᵐ[law P k] D := by
  let μ := law P k
  let T := {a | ∃ d, Chart F B d ∧ μ d = a}
  have em : T.Nonempty := ⟨μ ∅,∅,⟨MeasurableSet.empty,fun _ => Classical.arbitrary H,
    fun _ _ => measurable_const.nullMeasurable,fun w hw => (notMem_empty w hw).elim⟩,rfl⟩
  obtain ⟨u,_,hu,all⟩ := exists_seq_tendsto_sSup em (OrderTop.bddAbove _)
  choose D good e using all
  have ok := chartUnion F B D good
  refine ⟨_,ok,?_⟩
  intro E he
  have le : μ (E ∪ ⋃ i, D i) ≤ μ (⋃ i, D i) :=
    le_trans (le_sSup (s := T) ⟨_,chartPair F B he ok,rfl⟩)
      (le_of_tendsto hu (Eventually.of_forall
        (fun i => (e i).symm.trans_le (measure_mono (subset_iUnion D i)))))
  have eq := ae_eq_of_subset_of_measure_ge subset_union_right le ok.1.nullMeasurableSet
    (measure_ne_top _ _)
  filter_upwards [eq] with w hw
  intro h
  exact Eq.mpr hw (Or.inl h)
end
end Anchor

/-! ## Subproduct -/
/-! A section of an admissible chart is again admissible. The largest probability of
a chart therefore decays exponentially in the presence of a single gap. -/
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace Anchor
noncomputable section
variable {X H : Type} [MeasurableSpace X] [MeasurableSpace H]
  (F : H → Set X) (B : Set H)

lemma chartPull {k m : ℕ} {D : Set (Word m X)} (hd : Chart F B D)
    {f : Word k X → Word m X} (hf : Measurable f)
    (sub : ∀ w j, ∃ i, f w i = w j) : Chart F B (f ⁻¹' D) := by
  obtain ⟨hd,g,hg,fit⟩ := hd
  refine ⟨hf hd,_,regularPull hg hf,fun w hw => ⟨(fit _ hw).1,?_⟩⟩
  intro j
  obtain ⟨i,e⟩ := sub w j
  exact e ▸ (fit _ hw).2 i

variable (P : Measure X) [IsProbabilityMeasure P]
lemma chartBlock {k m : ℕ} {D : Set (Word k X)} (hd : Chart F B D)
    (mx : ∀ E, Chart F B E → E ≤ᵐ[law P k] D)
    {E : Set (Word (k + m) X)} (he : Chart F B E)
    {L : ℝ≥0∞} (tail : ∀ S : Set (Word m X), Chart F B S → law P m S ≤ L) :
    law P (k+m) E ≤ L * law P k D := by
  let T := (split X k m).symm ⁻¹' E
  have ht : MeasurableSet T := he.1.preimage (split X k m).symm.measurable
  have sub : ∀ᵐ z ∂(law P k).prod (law P m), z ∈ T → z.1 ∈ D := by
    have h : MeasurableSet {z | z ∈ T → z.1 ∈ D} := by
      simp only [imp_iff_not_or]
      exact ht.compl.union (hd.1.preimage measurable_fst)
    apply (Measure.ae_prod_iff_ae_ae h).mpr
    apply (Measure.ae_ae_comm h).mpr
    apply Eventually.of_forall
    intro y
    let f := fun x => (split X k m).symm (x,y)
    have hm : Measurable f :=
      (split X k m).symm.measurable.comp (measurable_id.prodMk measurable_const)
    apply mx (f ⁻¹' E)
    apply chartPull F B he hm
    intro w j
    exact ⟨finSumFinEquiv (Sum.inl j),
      congrFun (congrArg Prod.fst ((split X k m).apply_symm_apply (w,y))) j⟩
  have ae : T ≤ᵐ[(law P k).prod (law P m)] (T ∩ (Prod.fst ⁻¹' D) : Set (Word k X × Word m X)) :=
    sub.mono (fun _ h hx => ⟨hx,h hx⟩)
  have ht' : MeasurableSet (T ∩ Prod.fst ⁻¹' D) := ht.inter (hd.1.preimage measurable_fst)
  have eq : law P (k+m) E = (law P k).prod (law P m) T :=
    ((splitLaw P k m).symm (split X k m)).measure_preimage he.1.nullMeasurableSet |>.symm
  rw [eq]
  apply (measure_mono_ae ae).trans
  rw [Measure.prod_apply ht',← lintegral_indicator_const₀ hd.1.nullMeasurableSet]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx]
    let f := fun y => (split X k m).symm (x,y)
    have hm : Measurable f := (split X k m).symm.measurable.comp (measurable_const.prodMk measurable_id)
    apply (measure_mono (preimage_mono inter_subset_left)).trans
    apply tail (f ⁻¹' E)
    apply chartPull F B he hm
    intro w j
    exact ⟨finSumFinEquiv (Sum.inr j),
      congrFun (congrArg Prod.snd ((split X k m).apply_symm_apply (x,w))) j⟩
  · rw [Set.indicator_of_notMem hx]
    have e : Prod.mk x ⁻¹' (T ∩ Prod.fst ⁻¹' D) = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun _ h => hx h.2)
    change law P m (Prod.mk x ⁻¹' (T ∩ Prod.fst ⁻¹' D)) ≤ 0
    rw [e,measure_empty]

theorem chartPow {k : ℕ} (hk : 0 < k) {D : Set (Word k X)} (hd : Chart F B D)
    (mx : ∀ E, Chart F B E → E ≤ᵐ[law P k] D) (n : ℕ) :
    ∀ E : Set (Word n X), Chart F B E → law P n E ≤ law P k D ^ (n/k) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n < k
    · intro E _
      rw [Nat.div_eq_of_lt e,pow_zero]
      exact prob_le_one
    · have t := ih (n-k) (by omega)
      generalize eq : n - k = m at t
      rw [show n = k + m by omega,Nat.add_div_left _ hk,pow_succ]
      exact fun _ he => chartBlock F B P hd mx he t

end
end Anchor

/-! ## Tilt -/
/-! Completion measurability of conditional losses follows by tilting the
original distribution. No joint measurability of the varying learner is used. -/
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace Anchor
noncomputable section

variable {X H : Type} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]

lemma lawAC (Q : Measure X) [IsProbabilityMeasure Q] (h : P ≪ Q) (n : ℕ) :
    law P n ≪ law Q n := by
  induction n with
  | zero =>
    have e : law P 0 = law Q 0 := by
      apply Measure.pi_eq
      intro E _
      simp [Measure.pi_pi]
    rw [e]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0
    have rep : ∀ μ : Measure X, IsProbabilityMeasure μ →
        MeasurePreserving e.symm (μ.prod (law μ n)) (law μ (n+1)) :=
      fun μ _ => (measurePreserving_piFinSuccAbove
        (α := fun _ : Fin (n+1) => X) (fun _ => μ) 0).symm _
    intro D hd
    rw [← (rep P inferInstance).measure_preimage_emb e.symm.measurableEmbedding]
    rw [← (rep Q inferInstance).measure_preimage_emb e.symm.measurableEmbedding] at hd
    exact (h.prod ih) hd

def tilt (E : Set X) : Measure X := (1 + P E)⁻¹ • (P + P.restrict E)

omit [IsProbabilityMeasure P] in
lemma tiltApply (E : Set X) (he : MeasurableSet E) (D : Set X) :
    tilt P E D = (1 + P E)⁻¹ * (P D + P (E ∩ D)) := by
  rw [tilt,Measure.smul_apply,smul_eq_mul,Measure.add_apply,Measure.restrict_apply' he,
    inter_comm D E]

omit [IsProbabilityMeasure P] in
lemma tiltPos (E : Set X) : 1 + P E ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'

lemma tiltFinite (E : Set X) : 1 + P E ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,measure_ne_top _ _⟩

lemma tiltProb (E : Set X) (he : MeasurableSet E) : IsProbabilityMeasure (tilt P E) := by
  constructor
  rw [tiltApply P E he,measure_univ,inter_univ,ENNReal.inv_mul_cancel (tiltPos P E) (tiltFinite P E)]

lemma tiltAC (E : Set X) (he : MeasurableSet E) : P ≪ tilt P E := by
  intro S hs
  rw [tiltApply P E he,mul_eq_zero] at hs
  exact nonpos_iff_eq_zero.mp (le_self_add.trans_eq
    (hs.resolve_left (ENNReal.inv_ne_zero.mpr (tiltFinite P E))))

variable (F : H → Set X)

omit [IsProbabilityMeasure P] in
lemma tiltReal (hr : approximate P F) (E : Set X) (he : MeasurableSet E) :
    approximate (tilt P E) F := by
  intro ε hε
  obtain ⟨i,hi⟩ := hr _ (ENNReal.half_pos hε.ne')
  refine ⟨i,?_⟩
  rw [tiltApply P E he]
  calc
    _ ≤ 1 * (P (F i) + P (E ∩ F i)) := mul_le_mul_left (ENNReal.inv_le_one.mpr le_self_add) _
    _ < ε / 2 + ε / 2 := by
      rw [one_mul]
      exact ENNReal.add_lt_add hi ((measure_mono inter_subset_right).trans_lt hi)
    _ = ε := ε.add_halves

lemma tiltTestMeas (hr : approximate P F) (A : Rule X H)
    (reg : ∀ Q : Measure X, IsProbabilityMeasure Q → approximate Q F →
      ∀ n, AEMeasurable (fun w => Q (F (A n w))) (law Q n))
    (E : Set X) (he : MeasurableSet E) (t : ℝ≥0∞) (n : ℕ) :
    NullMeasurableSet {w | t < P (E ∩ F (A n w))} (law P n) := by
  have := tiltProb P E he
  have h := (reg _ this (tiltReal P F hr E he) n).mono_ac (lawAC P _ (tiltAC P E he) n)
  have eq : {w | t < P (E ∩ F (A n w))} =
      {w | P (F (A n w)) + t < (1 + P E) * tilt P E (F (A n w))} := by
    ext w
    simp only [mem_ofPred_eq,tiltApply P E he,
      ENNReal.mul_inv_cancel_left (tiltPos P E) (tiltFinite P E),
      ENNReal.add_lt_add_iff_left (measure_ne_top _ _)]
  rw [eq]
  exact nullMeasurableSet_lt ((reg P inferInstance hr n).add aemeasurable_const)
    (aemeasurable_const.mul h)

end
end Anchor

/-! ## Frontier -/
/-! From a single inconsistent-in-risk ERM to full-measure interpolation charts. -/
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace Anchor
noncomputable section
variable {X H : Type} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
  (F : H → Set X) (A : Rule X H)

def keep (a : ℝ≥0∞) : Choice X H :=
  fun n w i => i = A n w ∧ a ≤ P (F i) ∧ ∀ j, w j ∉ F i

lemma learnerBound (hr : approximate P F) (hd : Minimizes F A)
    (n : ℕ) (a : ℝ≥0∞) :
    risk F P A n ≤ a + chance P (keep P F A a) univ n := by
  let S := output (keep P F A a) univ n
  have up : ∀ᵐ w ∂law P n, P (F (A n w)) ≤ a + S.indicator 1 w := by
    filter_upwards [fits F P hr hd n] with w hw
    by_cases e : a ≤ P (F (A n w))
    · have h : w ∈ S := ⟨A n w,mem_univ _,rfl,e,hw⟩
      rw [Set.indicator_of_mem h,Pi.one_apply]
      exact prob_le_one.trans le_add_self
    · exact (le_of_not_ge e).trans le_self_add
  apply (lintegral_mono_ae up).trans
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  exact add_le_add_right (lintegral_indicator_one_le _) _

lemma positiveThreshold (hr : approximate P F) (hd : Minimizes F A)
    (bad : ¬ Tendsto (risk F P A) atTop (𝓝 0)) :
    ∃ a : ℝ≥0∞, 0 < a ∧ ¬ fades P (keep P F A a) univ := by
  by_contra! h
  apply bad
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have ha := ENNReal.half_pos hε.ne'
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (h _ ha) _ ha] with n hn
  exact (learnerBound P F A hr hd n _).trans ((add_le_add_right hn _).trans_eq ε.add_halves)

def tests {m : ℕ} (E : Word m (Set X)) (c : ℝ≥0∞) : Set H :=
  {h | ∀ i, c * P (E i) < P (E i ∩ F h)}

lemma retainedEvent (hr : approximate P F) (hd : Minimizes F A)
    (reg : ∀ Q : Measure X, IsProbabilityMeasure Q → approximate Q F →
      ∀ n, AEMeasurable (fun w => Q (F (A n w))) (law Q n))
    {m : ℕ} (E : Word m (Set X)) (he : ∀ i, MeasurableSet (E i))
    (c a : ℝ≥0∞) (n : ℕ) :
    NullMeasurableSet (output (keep P F A a) (tests P F E c) n) (law P n) := by
  let B := {w | A n w ∈ tests P F E c}
  have mb : NullMeasurableSet B (law P n) := by
    change NullMeasurableSet {w | ∀ i, c * P (E i) < P (E i ∩ F (A n w))} _
    rw [Set.ofPred_forall]
    exact NullMeasurableSet.iInter (fun i => tiltTestMeas P F hr A reg _ (he i) _ _)
  have ma : NullMeasurableSet {w | a ≤ P (F (A n w))} (law P n) :=
    (reg P inferInstance hr n).nullMeasurable measurableSet_Ici
  apply (mb.inter ma).congr
  filter_upwards [fits F P hr hd n] with w hw
  apply propext
  exact ⟨fun x => ⟨_,x.1,rfl,x.2,hw⟩, by rintro ⟨_,h,rfl,t,_⟩; exact ⟨h,t⟩⟩

variable [MeasurableSpace H]
def fullChart (B : Set H) (k : ℕ) : Prop :=
  ∃ D : Set (Word k X), Chart F B D ∧ law P k D = 1

theorem keepChart {a : ℝ≥0∞} {B : Set H} (reg : ∀ n, regularRule (A n))
    (hm : ∀ n, NullMeasurableSet (output (keep P F A a) B n) (law P n))
    (h : ¬ fades P (keep P F A a) B) (k : ℕ) (hk : 0 < k) : fullChart P F B k := by
  have : Nonempty H := ⟨A 0 Fin.elim0⟩
  obtain ⟨D,hd,mx⟩ := maximalChart F B P k
  refine ⟨D,hd,le_antisymm prob_le_one ?_⟩
  by_contra! e
  have t := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one e
  have td : Tendsto (fun n => n / k) atTop atTop := by
    apply tendsto_atTop.2
    intro i
    filter_upwards [eventually_ge_atTop (i*k)] with n hn
    exact (Nat.le_div_iff_mul_le hk).2 hn
  apply h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (t.comp td) (fun _ => zero_le)
  intro n
  obtain ⟨E,sub,me,eq⟩ := (hm n).exists_measurable_subset_ae_eq
  unfold chance
  rw [← measure_congr eq]
  apply chartPow F B P hk hd mx
  refine ⟨me,A n,reg n,?_⟩
  intro w hw
  obtain ⟨_,hi,rfl,_,fit⟩ := sub hw
  exact ⟨hi,fit⟩

end
end Anchor

/-! ## TestCriterion -/
/-! A selector-sensitive theorem on arbitrary measurable sample and output spaces.
The only well-posedness condition is the existence of the source expectations. -/
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace Anchor
noncomputable section

variable {X H : Type} [MeasurableSpace X] [MeasurableSpace H]
  (P : Measure X) [IsProbabilityMeasure P] (F : H → Set X) (color : X → Bool)

def chartPressure (c : ℝ≥0∞) (R : Set X) : Prop :=
  ∀ m (E : Word m (Set X)), (∀ i, MeasurableSet (E i)) → (∀ i, E i ⊆ R) →
    (∀ i, P (E i) ≠ 0) → ∀ k, 0 < k → fullChart P F (tests P F E c) k

def ChartPattern : Prop :=
  ∃ Q : Measure X, IsProbabilityMeasure Q ∧ (∃ t b, Q (F t) = 0 ∧ Q {x | color x ≠ b} = 0) ∧
    ∃ c : ℝ≥0∞, 0 < c ∧ chartPressure Q F c univ

theorem chartRegion (hm : ∀ h, MeasurableSet (F h))
    (ok : Legal F (rulesFor F)) (hr : approximate P F) (A : Rule X H)
    (ha : A ∈ rulesFor F) (bad : ¬ Tendsto (risk F P A) atTop (𝓝 0)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∃ R, MeasurableSet R ∧ P R ≠ 0 ∧ chartPressure P F c R := by
  obtain ⟨a,pa,h⟩ := positiveThreshold P F A hr ha.1 bad
  obtain ⟨b,pb,hba⟩ := exists_between pa
  obtain ⟨c,pc,hcb⟩ := exists_between pb
  obtain ⟨U,hu⟩ := persistent P _ h
  have high : {i | a ≤ P (F i)} ∈ U := by
    by_contra h'
    apply hu _ (Ultrafilter.compl_mem_iff_notMem.mpr h')
    exact fadesEmpty P _ _ (fun _ _ _ hi t => hi t.2.1)
  obtain ⟨R,hR,hp,hl⟩ := region P F U hm hcb hba high
  refine ⟨c,pc,R,hR,hp,?_⟩
  intro m E he hs ne
  have hh := simultaneous P F U (E := E) (fun i => hl _ (he i) (hs i) (ne i))
  exact keepChart P F A ha.2 (retainedEvent P F A hr ha.1 (ok A ha).2 E he c a) (hu _ hh)

theorem restrictChart {R S : Set X} (hs : MeasurableSet S) (hp : P S ≠ 0)
    (hSR : S ⊆ R) {c : ℝ≥0∞} (h : chartPressure P F c R) :
    chartPressure (given P S) F c univ := by
  intro m E he _ ne k hk
  let E' := fun i => E i ∩ S
  have np : ∀ i, P (E' i) ≠ 0 := by
    intro i hz
    apply ne i
    rw [givenApply P S hs,show P (E i ∩ S) = 0 from hz,mul_zero]
  have sub : ∀ i, E' i ⊆ R := fun _ => inter_subset_right.trans hSR
  obtain ⟨D,⟨hd,f,hf,hfit⟩,full⟩ := h m E' (fun i => (he i).inter hs) sub np k hk
  refine ⟨D,⟨hd,f,hf,?_⟩,fullGiven P S hs hp full⟩
  intro w hw
  obtain ⟨hi,fit⟩ := hfit w hw
  refine ⟨?_,fit⟩
  intro j
  have t := ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr (measure_ne_top P S))
    (ENNReal.inv_ne_top.mpr hp) (hi j)
  rw [givenApply P S hs,givenApply P S hs,mul_left_comm,inter_right_comm (E j) (F (f w)) S]
  exact t

theorem chartNecessity (hm : ∀ h, MeasurableSet (F h)) (hc : Measurable color)
    (ok : Legal F (rulesFor F)) (bad : ¬ Universal F (rulesFor F)) :
    (rulesFor F).Nonempty ∧ ChartPattern F color := by
  unfold Universal at bad
  push Not at bad
  obtain ⟨Q,hQ,hr,A,ha,fail⟩ := bad
  obtain ⟨c,cp,R,hR,hp,ht⟩ := chartRegion Q F hm ok hr A ha fail
  obtain ⟨W,sub,hw,pw,t,b,good⟩ := monochrome Q R F hm hr color hc hR hp
  refine ⟨⟨A,ha⟩,given Q W,givenProbability Q W hw pw,⟨t,b,?_,?_⟩,c,cp,
    restrictChart Q F hw pw sub ht⟩
  · have e : F t ∩ W = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun x hx => (good x hx.2).1 hx.1)
    rw [givenApply Q W hw,e,measure_empty,mul_zero]
  · have e : {x | color x ≠ b} ∩ W = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun x hx => hx.1 (good x hx.2).2)
    rw [givenApply Q W hw,e,measure_empty,mul_zero]

lemma oneChart {c : ℝ≥0∞} (h : chartPressure P F c univ) (A : Rule X H)
    (ha : A ∈ rulesFor F) (n : ℕ) :
    ∃ f : Word n X → H, regularRule f ∧ (∀ w i, count F w (f w) ≤ count F w i) ∧
      (0 < n → ∀ᵐ w ∂law P n, c ≤ P (F (f w))) := by
  classical
  by_cases hn : 0 < n
  case neg => exact ⟨A n,ha.2 n,ha.1 n,fun h => (hn h).elim⟩
  obtain ⟨D,⟨md,f,hf,fit⟩,full⟩ := h 1 (fun _ => univ) (fun _ => MeasurableSet.univ)
    (fun _ => Subset.rfl) (by simp) n hn
  let g := fun w => if w ∈ D then f w else A n w
  refine ⟨g,?_,?_,?_⟩
  · intro μ hμ
    have d := md.nullMeasurableSet (μ := μ)
    exact Measurable.ite (α := NullMeasurableSpace (Word n X) μ) d
      (hf μ hμ).measurable' (ha.2 n μ hμ).measurable'
  · intro w i
    unfold g
    split
    next hw =>
      rw [(countZero F _ _).mpr (fit w hw).2]
      exact Nat.zero_le _
    next => exact ha.1 n w i
  · intro _
    have h' : ∀ᵐ w ∂law P n, w ∈ D := by
      rw [ae_iff]
      change law P n Dᶜ = 0
      rw [prob_compl_eq_one_sub md,full,tsub_self]
    filter_upwards [h'] with w hw
    have e := (fit w hw).1 0
    rw [measure_univ,mul_one,univ_inter] at e
    simpa only [g,if_pos hw] using e.le

theorem chartSufficiency (base : (rulesFor F).Nonempty) (pat : ChartPattern F color) :
    ¬ Universal F (rulesFor F) := by
  obtain ⟨A,ha⟩ := base
  obtain ⟨Q,hq,⟨t,_,f,_⟩,c,cp,ht⟩ := pat
  choose B reg opt hit using oneChart Q F ht A ha
  intro u
  have lim := u Q hq (fun ε hε => ⟨t,f.trans_lt hε⟩) B ⟨opt,reg⟩
  apply cp.not_ge
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := lintegral_mono_ae (hit n hn)
  rw [lintegral_const,measure_univ,mul_one] at h
  exact h

theorem measurableCriterion (hm : ∀ h, MeasurableSet (F h)) (hc : Measurable color)
    (ok : Legal F (rulesFor F)) :
    ¬ Universal F (rulesFor F) ↔ (rulesFor F).Nonempty ∧ ChartPattern F color :=
  ⟨chartNecessity F color hm hc ok,fun ⟨base,pat⟩ => chartSufficiency F color base pat⟩
end
end Anchor

/-! ## Uniform -/
/-! Fixed-law convergence of the whole family is uniform in the rule.
The converse diagonal uses only the fact that a learner is a sequence. -/
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal
namespace Anchor
noncomputable section
variable {X H : Type} [MeasurableSpace X] [MeasurableSpace H] (F : H → Set X)

def AllAtOnce : Prop :=
  ∀ P : Measure X, IsProbabilityMeasure P → approximate P F →
    ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ A ∈ rulesFor F, risk F P A n ≤ ε

theorem uniformInRules : Universal F (rulesFor F) ↔ AllAtOnce F := by
  classical
  constructor
  · intro ok P hp hr ε hε
    by_cases h : (rulesFor F).Nonempty
    case neg => exact Eventually.of_forall (fun _ A ha => (h ⟨A,ha⟩).elim)
    obtain ⟨base,hb⟩ := h
    have pick : ∀ n, ∃ A ∈ rulesFor F,
        (∃ B ∈ rulesFor F, ε < risk F P B n) → ε < risk F P A n := by
      intro n
      by_cases t : ∃ B ∈ rulesFor F, ε < risk F P B n
      · obtain ⟨A,ha,he⟩ := t
        exact ⟨A,ha,fun _ => he⟩
      · exact ⟨base,hb,fun e => (t e).elim⟩
    choose A ha hits using pick
    let D : Rule X H := fun n => A n n
    have d : D ∈ rulesFor F := ⟨fun n => (ha n).1 n,fun n => (ha n).2 n⟩
    filter_upwards [ENNReal.tendsto_nhds_zero.mp (ok P hp hr D d) ε hε] with n hn
    intro B hB
    exact le_of_not_gt (fun e => hn.not_gt (hits n ⟨B,hB,e⟩))
  · intro u P hp hr A ha
    exact ENNReal.tendsto_nhds_zero.mpr
      (fun ε hε => (u P hp hr ε hε).mono (fun _ h => h A ha))


/-- The law is fixed, and an entire error schedule can be enforced by one learner. -/
def Collapse : Prop :=
  ∃ P : Measure X, IsProbabilityMeasure P ∧ (∃ h, P (F h) = 0) ∧
    ∀ r : ℕ → ℝ≥0∞, (∀ n, r n < 1) → ∃ A ∈ rulesFor F,
      ∀ n, 0 < n → r n ≤ risk F P A n

theorem diagonalExtreme : Extreme F (rulesFor F) ↔ Collapse F := by
  constructor
  · rintro ⟨P,hP,t,e⟩
    refine ⟨P,hP,t,?_⟩
    intro r hr
    choose A ha bound using fun n => e (r n) (hr n)
    exact ⟨(fun n => A n n),⟨fun n => (ha n).1 n,fun n => (ha n).2 n⟩,
      fun n => bound n n⟩
  · rintro ⟨P,hP,t,e⟩
    exact ⟨P,hP,t,fun r hr => e (fun _ => r) (fun _ => hr)⟩

/-- The same fixed-law bounds apply to mixtures over arbitrary independent seeds. -/
theorem mixtureBound (u : AllAtOnce F) (P : Measure X) [IsProbabilityMeasure P]
    (hr : approximate P F) (ε : ℝ≥0∞) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω),
      IsProbabilityMeasure μ → ∀ a : Ω → Rule X H, (∀ᵐ w ∂μ, a w ∈ rulesFor F) →
        (∫⁻ w, risk F P (a w) n ∂μ) ≤ ε := by
  filter_upwards [u P inferInstance hr ε he] with n hn
  intro Ω m μ hp a ha
  have l := lintegral_mono_ae (ha.mono fun w hw => hn _ hw)
  rw [lintegral_const,measure_univ,mul_one] at l
  exact l

local instance : MetricSpace Bool := TopologicalSpace.metrizableSpaceMetric Bool
variable [MetricSpace X] [SecondCountableTopology X] [BorelSpace X]
    [IsCompletelyMetrizableSpace X] [StandardBorelSpace H] [Nonempty H]
    (h : H → X → Bool)

theorem obstructionCollapse (hm : Measurable (fun p : H × X => h p.1 p.2)) :
    BinaryPattern h ↔ Collapse (errorSet h) :=
  (not_not.symm.trans (not_congr (borelCriterion h hm)).symm).trans
    ((borelDichotomy h hm).trans (diagonalExtreme _))

end
end Anchor
