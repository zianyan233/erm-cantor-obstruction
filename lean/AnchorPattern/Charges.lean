import AnchorPattern.Fusion
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.Analysis.SpecificLimits.Basic

/-! ## Charge -/
/-! A limit of submeasures dominated by a fixed finite measure is a measure. -/
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace Anchor
noncomputable section

variable {X H : Type} [MeasurableSpace X] (U : Ultrafilter H)

def mass (D : H → Measure X) (E : Set X) : ℝ≥0∞ :=
  (U : Filter H).limUnder (fun h => D h E)

lemma massLim (D : H → Measure X) (E : Set X) :
    Tendsto (fun h => D h E) (U : Filter H) (𝓝 (mass U D E)) := by
  apply tendsto_nhds_limUnder
  let g := fun h => D h E
  obtain ⟨z,_,hz⟩ := isCompact_univ.ultrafilter_le_nhds' (U.map g) (show univ ∈ ((U.map g) : Filter ℝ≥0∞) from univ_mem)
  exact ⟨z,hz⟩

lemma massSumLe (D : H → Measure X) {f : ℕ → Set X} (hm : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) :
    ∑' i, mass U D (f i) ≤ mass U D (⋃ i, f i) := by
  apply tsum_le_of_sum_le' zero_le
  intro t
  have hsum := tendsto_finsetSum (f := fun i h => D h (f i)) t (fun i _ => massLim U D (f i))
  apply le_of_tendsto_of_tendsto' hsum (massLim U D _)
  intro h
  rw [← measure_biUnion_finset (hd.set_pairwise ↑t) (fun i _ => hm i)]
  exact measure_mono (fun x hx => by
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨i,hi⟩)

variable (P : Measure X) [IsFiniteMeasure P] (D G : H → Measure X)

omit [IsFiniteMeasure P] in
lemma splitLim (h : ∀ i, D i + G i = P) (E : Set X) :
    mass U D E + mass U G E = P E := by
  have a := (massLim U D E).add (massLim U G E)
  have b : (fun i => D i E + G i E) = (fun _ : H => P E) := by
    funext i
    exact congrArg (fun ν : Measure X => ν E) (h i)
  rw [b] at a
  exact tendsto_nhds_unique a tendsto_const_nhds

lemma massSum (h : ∀ i, D i + G i = P) {f : ℕ → Set X} (hm : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) :
    mass U D (⋃ i, f i) = ∑' i, mass U D (f i) := by
  apply le_antisymm _ (massSumLe U D hm hd)
  have t : mass U G (⋃ i, f i) ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (le_add_self.trans_eq (splitLim U P D G h _)) (measure_lt_top P _))
  apply ENNReal.le_of_add_le_add_right t
  rw [splitLim U P D G h _,measure_iUnion hd hm]
  have e : (fun i => P (f i)) = (fun i => mass U D (f i) + mass U G (f i)) :=
    funext fun i => (splitLim U P D G h (f i)).symm
  rw [e, ENNReal.tsum_add]
  exact add_le_add_right (massSumLe U G hm hd) _

lemma massEmpty : mass U D ∅ = 0 := by
  have h := massLim U D ∅
  simp only [measure_empty] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem limitMeasure (h : ∀ i, D i + G i = P) :
    ∃ ν : Measure X, ν ≤ P ∧
      ∀ E, MeasurableSet E → Tendsto (fun i => D i E) (U : Filter H) (𝓝 (ν E)) := by
  let ν : Measure X := Measure.ofMeasurable (fun E _ => mass U D E) (massEmpty U D)
    (fun _ hm hd => massSum U P D G h hm hd)
  have hv : ∀ E, MeasurableSet E → ν E = mass U D E :=
    fun E hm => Measure.ofMeasurable_apply E hm
  refine ⟨ν, Measure.le_iff.mpr (fun E hm => ?_),fun E hm => ?_⟩
  · rw [hv E hm]
    exact le_self_add.trans_eq (splitLim U P D G h E)
  · rw [hv E hm]
    exact massLim U D E
end
end Anchor

/-! ## Region -/
/-! Hahn decomposition produces one region supporting all finite error tests. -/
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace Anchor
noncomputable section

variable {X H I : Type} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
  (F : H → Set X) (U : Ultrafilter H)

theorem control (hm : ∀ h, MeasurableSet (F h)) :
    ∃ ν : Measure X, ν ≤ P ∧
      ∀ E, MeasurableSet E → Tendsto (fun h => P (E ∩ F h)) (U : Filter H) (𝓝 (ν E)) := by
  obtain ⟨ν,hv,h⟩ := limitMeasure U P (fun i => P.restrict (F i))
    (fun i => P.restrict (F i)ᶜ) (fun i => Measure.restrict_add_restrict_compl (hm i))
  refine ⟨ν,hv,fun E he => ?_⟩
  simpa only [Measure.restrict_apply he] using h E he

lemma localRegion {ν : Measure X} (hv : ν ≤ P) {b : ℝ≥0∞} (h : b < ν univ) :
    ∃ R, MeasurableSet R ∧ P R ≠ 0 ∧
      ∀ E, MeasurableSet E → E ⊆ R → b * P E ≤ ν E := by
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_of_le P hv
  have hf : b < ∞ := h.trans (measure_lt_top ν _)
  have : IsFiniteMeasure (b • P) :=
    ⟨by rw [Measure.smul_apply, measure_univ,smul_eq_mul,mul_one]; exact hf⟩
  obtain ⟨R,hR,lo,up⟩ := hahn_decomposition ν (b • P)
  refine ⟨R,hR,?_,fun E he e => ?_⟩
  · intro z
    have z' : ν R = 0 := nonpos_iff_eq_zero.mp ((hv R).trans_eq z)
    have eq : ν univ = ν Rᶜ := by
      rw [← measure_inter_add_sdiff univ hR,univ_inter,z',zero_add]
      congr 1; ext x; simp
    have hle := up Rᶜ hR.compl (Subset.refl _)
    have hu := hle.trans (measure_mono (Set.subset_univ _))
    rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one] at hu
    exact h.not_ge (eq.trans_le hu)
  · simpa only [Measure.smul_apply,smul_eq_mul] using lo E he e

theorem region (hm : ∀ h, MeasurableSet (F h)) {a b c : ℝ≥0∞} (hbc : c < b)
    (hba : b < a) (high : ∀ᶠ h in (U : Filter H), a ≤ P (F h)) :
    ∃ R, MeasurableSet R ∧ P R ≠ 0 ∧
      ∀ E, MeasurableSet E → E ⊆ R → P E ≠ 0 →
        ∀ᶠ h in (U : Filter H), c * P E < P (E ∩ F h) := by
  obtain ⟨ν,hν,hlim⟩ := control P F U hm
  have t := hlim univ MeasurableSet.univ
  simp only [univ_inter] at t
  have hb : b < ν univ := hba.trans_le (ge_of_tendsto t high)
  obtain ⟨R,hR,hp,hl⟩ := localRegion P hν hb
  refine ⟨R,hR,hp,?_⟩
  intro E he hs hp'
  have hlt := (ENNReal.mul_lt_mul_left hp' (measure_ne_top P E) hbc).trans_le (hl E he hs)
  exact (hlim E he).eventually (lt_mem_nhds hlt)

omit [IsProbabilityMeasure P] in
lemma simultaneous [Finite I] {E : I → Set X} {c : ℝ≥0∞}
    (ht : ∀ i, ∀ᶠ h in (U : Filter H), c * P (E i) < P (E i ∩ F h)) :
    {h | ∀ i, c * P (E i) < P (E i ∩ F h)} ∈ U :=
  eventually_all.mpr ht
end
end Anchor

/-! ## Blocks -/
/-! Exponential decay from one forbidden block, even for outer probabilities. -/
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace Anchor
noncomputable section

variable {X H : Type} [MeasurableSpace X]

def split (X : Type) [MeasurableSpace X] (m n : ℕ) :
    Word (m+n) X ≃ᵐ (Word m X × Word n X) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (m+n) => X) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => X))

lemma splitLaw (P : Measure X) [IsProbabilityMeasure P] (m n : ℕ) :
    MeasurePreserving (split X m n) (law P (m+n)) ((law P m).prod (law P n)) :=
  (measurePreserving_sumPiEquivProdPi (X := fun _ : Fin m ⊕ Fin n => X) (fun _ => P)).comp
    (preLaw P finSumFinEquiv)

def capable (F : H → Set X) (B : Set H) (n : ℕ) : Set (Word n X) :=
  {w | ∃ h ∈ B, ∀ i, w i ∉ F h}

variable (P : Measure X) [IsProbabilityMeasure P] (F : H → Set X) (B : Set H)

def prob (n : ℕ) := law P n (capable F B n)

lemma submul (m n : ℕ) : prob P F B (m+n) ≤ prob P F B m * prob P F B n := by
  have incl : capable F B (m+n) ⊆ split X m n ⁻¹' (capable F B m ×ˢ capable F B n) := by
    rintro w ⟨h,hb,hw⟩
    exact ⟨⟨h,hb,fun i => hw (finSumFinEquiv (Sum.inl i))⟩,
      ⟨h,hb,fun i => hw (finSumFinEquiv (Sum.inr i))⟩⟩
  unfold prob
  apply le_trans (measure_mono incl)
  rw [(splitLaw P m n).measure_preimage_emb (split X m n).measurableEmbedding,Measure.prod_prod]

lemma probPow (k : ℕ) (hk : 0 < k) (n : ℕ) : prob P F B n ≤ prob P F B k ^ (n/k) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h : n < k
      · rw [Nat.div_eq_of_lt h,pow_zero]
        exact prob_le_one
      · have sub := ih (n-k) (by omega)
        have a := (submul P F B (n-k) k).trans (mul_le_mul_left sub _)
        rw [← Nat.sub_add_cancel (show k ≤ n by omega), Nat.add_div_right _ hk, pow_succ]
        exact a

lemma probVanish (k : ℕ) (hk : 0 < k) (h : prob P F B k < 1) :
    Tendsto (prob P F B) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => n / k) atTop atTop := by
    apply tendsto_atTop.2
    intro i
    filter_upwards [eventually_ge_atTop (i*k)] with n hn
    exact (Nat.le_div_iff_mul_le hk).2 hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h).comp hd)
    (fun _ => zero_le) (probPow P F B k hk)
end
end Anchor

/-! ## Pressure -/
/-! From a persistent family of bad sample fits to one region with all finite test pressures.
No measurability of projections over the hypothesis class is assumed. -/
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace Anchor
noncomputable section

abbrev Choice (X H : Type) := (n : ℕ) → Word n X → H → Prop
variable {X H : Type} [MeasurableSpace X] (P : Measure X) (C : Choice X H)

def output (B : Set H) (n : ℕ) : Set (Word n X) := {w | ∃ h ∈ B, C n w h}
def chance (B : Set H) (n : ℕ) : ℝ≥0∞ := law P n (output C B n)
def fades (B : Set H) : Prop := Tendsto (chance P C B) atTop (𝓝 0)

lemma fadesEmpty (B : Set H) (h : ∀ n w i, i ∈ B → ¬ C n w i) : fades P C B := by
  have e : chance P C B = fun _ => 0 := by
    funext n
    have e' : output C B n = ∅ := eq_empty_iff_forall_notMem.mpr fun w ⟨i,hi,t⟩ => h n w i hi t
    rw [chance,e',measure_empty]
  rw [fades,e]
  exact tendsto_const_nhds

lemma fadesMono {A B : Set H} (h : fades P C B) (inc : A ⊆ B) : fades P C A := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
  intro n
  apply measure_mono
  rintro w ⟨i,hi,t⟩
  exact ⟨i,inc hi,t⟩

lemma fadesUnion {A B : Set H} (ha : fades P C A) (hb : fades P C B) :
    fades P C (A ∪ B) := by
  have t := Tendsto.add ha hb
  rw [zero_add] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => zero_le)
  intro n
  apply le_trans _ (measure_union_le (μ := law P n) (output C A n) (output C B n))
  apply measure_mono
  rintro w ⟨i,hi,t⟩
  exact hi.elim (fun h => Or.inl ⟨i,h,t⟩) (fun h => Or.inr ⟨i,h,t⟩)

def retained : Filter H where
  sets := {B | fades P C Bᶜ}
  univ_sets := fadesEmpty P C _ fun _ _ _ hx => False.elim (hx (mem_univ _))
  sets_of_superset := fun hs inc => fadesMono P C hs (compl_subset_compl.mpr inc)
  inter_sets := by
    intro A B ha hb
    change fades P C (A ∩ B)ᶜ
    rw [compl_inter]
    exact fadesUnion P C ha hb

theorem persistent (h : ¬ fades P C univ) :
    ∃ U : Ultrafilter H, ∀ B ∈ U, ¬ fades P C B := by
  have : (retained P C).NeBot := by
    apply neBot_iff.mpr
    intro hb
    have hh : fades P C (∅ : Set H)ᶜ := empty_mem_iff_bot.mpr hb
    exact h (by simpa using hh)
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (retained P C)
  refine ⟨U,fun B hb hv => Ultrafilter.compl_notMem_iff.mpr hb (hU ?_)⟩
  change fades P C Bᶜᶜ
  simpa using hv

variable [IsProbabilityMeasure P] (F : H → Set X)

lemma allFit {B : Set H} (h : ¬ fades P C B)
    (fit : ∀ n w i, C n w i → ∀ j, w j ∉ F i) (k : ℕ) (hk : 0 < k) :
    prob P F B k = 1 := by
  apply le_antisymm prob_le_one
  by_contra! hl
  apply h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (probVanish P F B k hk hl) (fun _ => zero_le)
  intro n
  apply measure_mono
  rintro w ⟨i,hi,t⟩
  exact ⟨i,hi,fit n w i t⟩

def pressure (c : ℝ≥0∞) (R : Set X) : Prop :=
  ∀ m (E : Word m (Set X)), (∀ i, MeasurableSet (E i)) → (∀ i, E i ⊆ R) →
    (∀ i, P (E i) ≠ 0) → ∀ k, 0 < k →
      prob P F {h | ∀ i, c * P (E i) < P (E i ∩ F h)} k = 1

theorem persistOnRegion (hm : ∀ h, MeasurableSet (F h))
    (fit : ∀ n w i, C n w i → ∀ j, w j ∉ F i)
    {a b c : ℝ≥0∞} (hbc : c < b) (hba : b < a)
    (bad : ∀ n w i, C n w i → a ≤ P (F i)) (h : ¬ fades P C univ) :
    ∃ R, MeasurableSet R ∧ P R ≠ 0 ∧ pressure P F c R := by
  obtain ⟨U,hu⟩ := persistent P C h
  have high : {i | a ≤ P (F i)} ∈ U := by
    by_contra hh
    apply hu _ (Ultrafilter.compl_mem_iff_notMem.mpr hh)
    exact fadesEmpty P C _ (fun n w i hi hc => hi (bad n w i hc))
  obtain ⟨R,hr,hp,hl⟩ := region P F U hm hbc hba high
  refine ⟨R,hr,hp,?_⟩
  intro m E he hs ne k hk
  have hh := simultaneous P F U (E := E) (fun i => hl _ (he i) (hs i) (ne i))
  exact allFit P C F (hu _ hh) fit k hk

theorem envelopeRegion (hm : ∀ h, MeasurableSet (F h)) {a b c : ℝ≥0∞}
    (hbc : c < b) (hba : b < a)
    (fail : ¬ Tendsto (prob P F {i | a ≤ P (F i)}) atTop (𝓝 0)) :
    ∃ R, MeasurableSet R ∧ P R ≠ 0 ∧ pressure P F c R := by
  let C : Choice X H := fun _ w i => a ≤ P (F i) ∧ ∀ j, w j ∉ F i
  apply persistOnRegion P C F hm (fun _ _ _ t => t.2) hbc hba (fun _ _ _ t => t.1)
  have e : chance P C univ = prob P F {i | a ≤ P (F i)} := by
    funext n
    simp [chance,prob,output,capable,C]
  rwa [fades,e]

end
end Anchor

/-! ## Normalize -/
/-! Conditional laws turn local tests into a universal finite-test obstruction. -/
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace Anchor
noncomputable section

variable {X H : Type} [MeasurableSpace X] (P : Measure X) (S : Set X)

def given : Measure X := (P S)⁻¹ • P.restrict S

lemma givenApply (hs : MeasurableSet S) (E : Set X) :
    given P S E = (P S)⁻¹ * P (E ∩ S) := by
  rw [given,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' hs]

variable [IsProbabilityMeasure P]

theorem givenProbability (hs : MeasurableSet S) (hp : P S ≠ 0) :
    IsProbabilityMeasure (given P S) := by
  constructor
  rw [givenApply P S hs,univ_inter]
  exact ENNReal.inv_mul_cancel hp (measure_ne_top P S)

lemma prodGiven (hs : MeasurableSet S) (hp : P S ≠ 0) (n : ℕ) :
    law (given P S) n = ((P S)⁻¹ ^ n) • (law P n).restrict (univ.pi fun _ => S) := by
  have := givenProbability P S hs hp
  apply Measure.pi_eq
  intro E he
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (MeasurableSet.univ_pi he),
    ← Set.pi_inter_distrib,Measure.pi_pi]
  simp_rw [givenApply P S hs,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin]

theorem fullGiven (hs : MeasurableSet S) (hp : P S ≠ 0) {n : ℕ} {A : Set (Word n X)}
    (h : law P n A = 1) : law (given P S) n A = 1 := by
  have := givenProbability P S hs hp
  have he := Measure.measure_inter_eq_of_measure_eq
    (MeasurableSet.univ_pi (fun _ : Fin n => hs)) (h.trans measure_univ.symm)
    (subset_univ A) (measure_ne_top (law P n) A)
  calc
    law (given P S) n A = law (given P S) n univ := by
      rw [prodGiven P S hs hp,Measure.smul_apply,Measure.smul_apply,
        Measure.restrict_apply' (MeasurableSet.univ_pi (fun _ : Fin n => hs)),
        Measure.restrict_apply' (MeasurableSet.univ_pi (fun _ : Fin n => hs)),he]
    _ = 1 := measure_univ

theorem givenPressure (hs : MeasurableSet S) (hp : P S ≠ 0)
    {R : Set X} (hSR : S ⊆ R) (F : H → Set X) {c : ℝ≥0∞} (h : pressure P F c R) :
    pressure (given P S) F c univ := by
  have := givenProbability P S hs hp
  intro m E he _ ne k hk
  let E' := fun i => E i ∩ S
  have np : ∀ i, P (E' i) ≠ 0 := by
    intro i hz
    apply ne i
    rw [givenApply P S hs,show P (E i ∩ S) = 0 from hz,mul_zero]
  have sub : ∀ i, E' i ⊆ R := fun _ => inter_subset_right.trans hSR
  have a := h m E' (fun i => (he i).inter hs) sub np k hk
  apply le_antisymm prob_le_one
  rw [← fullGiven P S hs hp a]
  apply measure_mono
  rintro w ⟨i,hi,fit⟩
  refine ⟨i,fun j => ?_,fit⟩
  have t := ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr (measure_ne_top P S))
    (ENNReal.inv_ne_top.mpr hp) (hi j)
  rw [givenApply P S hs,givenApply P S hs,mul_left_comm,inter_right_comm (E j) (F i) S]
  exact t

def approximate (F : H → Set X) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ h, P (F h) < ε

omit [IsProbabilityMeasure P] in
theorem monochrome (F : H → Set X) (hm : ∀ h, MeasurableSet (F h)) (hr : approximate P F)
    (color : X → Bool) (hc : Measurable color)
    (hs : MeasurableSet S) (hp : P S ≠ 0) :
    ∃ W ⊆ S, MeasurableSet W ∧ P W ≠ 0 ∧
      ∃ h b, ∀ x ∈ W, x ∉ F h ∧ color x = b := by
  obtain ⟨h,hh⟩ := hr (P S) (pos_iff_ne_zero.mpr hp)
  let K := S ∩ (F h)ᶜ
  have hk : P K ≠ 0 := by
    intro z
    have h' := measure_inter_add_sdiff (μ := P) S (hm h)
    rw [show P (S \ F h) = 0 from z,add_zero] at h'
    exact hh.not_ge (h'.symm.trans_le (measure_mono inter_subset_right))
  let W := fun b => K ∩ (color ⁻¹' {b})
  have eq : (⋃ b, W b) = K := by
    ext x
    exact ⟨fun hx => (mem_iUnion.mp hx).elim (fun _ k => k.1),
      fun hx => mem_iUnion.mpr ⟨color x,hx,rfl⟩⟩
  rw [← eq] at hk
  obtain ⟨b,hb⟩ := exists_measure_pos_of_not_measure_iUnion_null hk
  refine ⟨W b,fun _ hx => hx.1.1,?_,hb.ne',h,b,fun _ hx => ⟨hx.1.2,hx.2⟩⟩
  exact (hs.inter (hm h).compl).inter (hc (measurableSet_singleton _))
end
end Anchor

/-! ## Envelope -/
/-! Complete finite-test characterization of distribution-wise version-space failure. -/
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace Anchor
noncomputable section
variable {X H : Type} [MeasurableSpace X] (F : H → Set X) (color : X → Bool)

/-- Worst fitting risk does not tend to zero in outer probability for a realizable law. -/
def Failure : Prop :=
  ∃ P : Measure X, IsProbabilityMeasure P ∧ approximate P F ∧
    ∃ a : ℝ≥0∞, 0 < a ∧ ¬ Tendsto (prob P F {i | a ≤ P (F i)}) atTop (𝓝 0)

/-- A fully realizable monochromatic law and a single positive threshold
that works simultaneously on each prescribed finite family of positive tests. -/
def Obstruction : Prop :=
  ∃ Q : Measure X, IsProbabilityMeasure Q ∧ (∃ t b, Q (F t) = 0 ∧ Q {x | color x ≠ b} = 0) ∧
    ∃ c : ℝ≥0∞, 0 < c ∧ pressure Q F c univ

theorem extractObstruction (hm : ∀ h, MeasurableSet (F h)) (hc : Measurable color)
    (bad : Failure F) : Obstruction F color := by
  obtain ⟨P,hP,hr,a,ha,fail⟩ := bad
  obtain ⟨d,hd,da⟩ := exists_between ha
  obtain ⟨c,cp,cd⟩ := exists_between hd
  obtain ⟨R,hR,hp,ht⟩ := envelopeRegion P F hm cd da fail
  obtain ⟨W,sub,hw,pw,t,b,good⟩ := monochrome P R F hm hr color hc hR hp
  refine ⟨given P W,givenProbability P W hw pw,⟨t,b,?_,?_⟩,c,cp,
    givenPressure P W hw pw sub F ht⟩
  · have e : F t ∩ W = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun x hx => (good x hx.2).1 hx.1)
    rw [givenApply P W hw,e,measure_empty,mul_zero]
  · have e : {x | color x ≠ b} ∩ W = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun x hx => hx.1 (good x hx.2).2)
    rw [givenApply P W hw,e,measure_empty,mul_zero]

lemma oneTest (Q : Measure X) [IsProbabilityMeasure Q] {c : ℝ≥0∞}
    (h : pressure Q F c univ) (k : ℕ) (hk : 0 < k) :
    prob Q F {i | c ≤ Q (F i)} k = 1 := by
  have full := h 1 (fun _ => univ) (fun _ => MeasurableSet.univ) (fun _ => Subset.rfl)
      (by simp) k hk
  simp only [measure_univ,mul_one,univ_inter] at full
  apply le_antisymm prob_le_one
  rw [← full]
  apply measure_mono
  rintro w ⟨i,hi,hw⟩
  exact ⟨i,(hi 0).le,hw⟩

theorem obstructionFailure (obs : Obstruction F color) : Failure F := by
  obtain ⟨Q,hq,⟨t,_,f,_⟩,c,cp,ht⟩ := obs
  refine ⟨Q,hq,fun ε hε => ⟨t,f.trans_lt hε⟩,c,cp,?_⟩
  intro lim
  have one : Tendsto (prob Q F {i | c ≤ Q (F i)}) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact (oneTest F Q ht k hk).symm
  exact one_ne_zero (tendsto_nhds_unique one lim)

theorem characterization (hm : ∀ h, MeasurableSet (F h)) (hc : Measurable color) :
    Failure F ↔ Obstruction F color :=
  ⟨extractObstruction F color hm hc, obstructionFailure F color⟩

end
end Anchor
