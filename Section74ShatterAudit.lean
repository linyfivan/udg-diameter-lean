module

public import Section74RowsAudit
public import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Nat.Choose.Bounds

namespace BaselineAudit

@[expose] public def dualTraces {I X : Type*} [DecidableEq I]
    (columns : Finset X) (rows : Finset I) (membership : I → X → Bool) : Finset (Finset I) :=
  columns.image (fun x ↦ rows.filter (fun i ↦ membership i x = true))

@[expose] public def DualTraceBound {I X : Type*} [DecidableEq I]
    (columns : Finset X) (membership : I → X → Bool) (constant exponent : ℕ) : Prop :=
  ∀ rows, (dualTraces columns rows membership).card ≤ constant * (rows.card + 1) ^ exponent

public theorem dualTraces_combine_le {I C X : Type*} [DecidableEq I] [DecidableEq C]
    (columns : Finset X) (sample : Finset I) (center : I → C)
    (left right : C → X → Bool) (combine : I → Bool → Bool → Bool) :
    (dualTraces columns sample
      (fun i x ↦ combine i (left (center i) x) (right (center i) x))).card ≤
      (dualTraces columns (sample.image center) left).card *
      (dualTraces columns (sample.image center) right).card := by
  let centers := sample.image center
  let decode (key : Finset C × Finset C) := sample.filter fun i ↦
    combine i (decide (center i ∈ key.1)) (decide (center i ∈ key.2)) = true
  have inclusion : dualTraces columns sample (fun i x ↦ combine i (left (center i) x) (right (center i) x))
      ⊆ ((dualTraces columns centers left ×ˢ dualTraces columns centers right).image decode) := by
    intro trace present
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp present
    let a := centers.filter (fun c ↦ left c x = true)
    let b := centers.filter (fun c ↦ right c x = true)
    refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    · exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    · ext i
      simp only [decode, Finset.mem_filter]
      by_cases hi : i ∈ sample
      · have hc : center i ∈ centers := Finset.mem_image_of_mem _ hi
        simp [a, b, hc, hi]
      · simp [hi]
  calc
    _ ≤ ((dualTraces columns centers left ×ˢ dualTraces columns centers right).image decode).card :=
      Finset.card_le_card inclusion
    _ ≤ (dualTraces columns centers left ×ˢ dualTraces columns centers right).card := Finset.card_image_le
    _ = _ := Finset.card_product _ _

public theorem dualTraceBound_combine {I C X : Type*} [DecidableEq I] [DecidableEq C]
    (columns : Finset X) (center : I → C) (left right : C → X → Bool)
    (combine : I → Bool → Bool → Bool) {a b d e : ℕ}
    (hl : DualTraceBound columns left a d) (hr : DualTraceBound columns right b e) :
    DualTraceBound columns (fun i x ↦ combine i (left (center i) x) (right (center i) x))
      (a * b) (d + e) := by
  intro sample
  have sizes : (sample.image center).card + 1 ≤ sample.card + 1 :=
    Nat.succ_le_succ Finset.card_image_le
  have h₁ := (hl (sample.image center)).trans
    (Nat.mul_le_mul_left a (Nat.pow_le_pow_left sizes d))
  have h₂ := (hr (sample.image center)).trans
    (Nat.mul_le_mul_left b (Nat.pow_le_pow_left sizes e))
  calc
    _ ≤ (dualTraces columns (sample.image center) left).card *
        (dualTraces columns (sample.image center) right).card :=
      dualTraces_combine_le columns sample center left right combine
    _ ≤ (a * (sample.card + 1) ^ d) * (b * (sample.card + 1) ^ e) := Nat.mul_le_mul h₁ h₂
    _ = _ := by rw [pow_add]; ac_rfl

public inductive AuxiliaryRow (V : Type*) where
  | previous (center : V)
  | typed (center : V)
  | cumulative (center : V)
  deriving DecidableEq

@[expose] public def AuxiliaryRow.center {V : Type*} : AuxiliaryRow V → V
  | .previous v | .typed v | .cumulative v => v

@[expose] public def AuxiliaryRow.combine {V : Type*} : AuxiliaryRow V → Bool → Bool → Bool
  | .previous _, a, _ => a
  | .typed _, _, b => b
  | .cumulative _, a, b => a || b

@[expose] public def AuxiliaryRow.tag {V : Type*} (k : ℕ) : AuxiliaryRow V → RoundRowFamily
  | .previous _ => .cumulative k
  | .typed _ => .typed (k + 1)
  | .cumulative _ => .cumulative (k + 1)

@[expose] public noncomputable def roundBallBit {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    (r : ℤ) (tag : RoundRowFamily) (s t : V) : Bool := by
  classical
  exact decide (t ∈ roundBallRow G kind r tag s)

public theorem auxiliaryRound_dualTraceBound {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (kind : V → ℕ) (r : ℤ) (k : ℕ) (columns : Finset V) {a b : ℕ}
    (previous : DualTraceBound columns (roundBallBit G kind r (.cumulative k)) a 4)
    (typed : DualTraceBound columns (roundBallBit G kind r (.typed (k + 1))) b 4) :
    DualTraceBound columns
      (fun (i : AuxiliaryRow V) x ↦ roundBallBit G kind r (i.tag k) i.center x) (a * b) 8 := by
  have same (i : AuxiliaryRow V) (x : V) :
      roundBallBit G kind r (i.tag k) i.center x =
        i.combine (roundBallBit G kind r (.cumulative k) i.center x)
          (roundBallBit G kind r (.typed (k + 1)) i.center x) := by
    classical
    cases i with
    | previous v => rfl
    | typed v => rfl
    | cumulative v =>
      apply Bool.eq_iff_iff.mpr
      simp [roundBallBit, AuxiliaryRow.tag, AuxiliaryRow.center, AuxiliaryRow.combine,
        roundBallRow_cumulative_succ, Set.mem_union, decide_eq_true_eq]
      exact or_congr ⟨decide_eq_true, of_decide_eq_true⟩ ⟨decide_eq_true, of_decide_eq_true⟩
  simpa only [← same] using dualTraceBound_combine columns AuxiliaryRow.center
    (roundBallBit G kind r (.cumulative k)) (roundBallBit G kind r (.typed (k + 1)))
    AuxiliaryRow.combine previous typed

public theorem dualTraceBound_taggedPair {C X : Type*} [DecidableEq C]
    (columns : Finset X) (left right : C → X → Bool) {a b d e : ℕ}
    (hl : DualTraceBound columns left a d) (hr : DualTraceBound columns right b e) :
    DualTraceBound columns (fun (i : C ⊕ C) x ↦ i.elim (fun c ↦ left c x) (fun c ↦ right c x))
      (a * b) (d + e) := by
  let center := Sum.elim (fun c : C ↦ c) (fun c : C ↦ c)
  let combine : C ⊕ C → Bool → Bool → Bool :=
    Sum.elim (fun _ a _ ↦ a) (fun _ _ b ↦ b)
  have eq (i : C ⊕ C) (x : X) :
      combine i (left (center i) x) (right (center i) x) =
        i.elim (fun c ↦ left c x) (fun c ↦ right c x) := by cases i <;> rfl
  simpa only [eq] using dualTraceBound_combine columns center left right combine hl hr

public theorem dualTraceBound_restrictColumns {I X : Type*} [DecidableEq I]
    {columns smaller : Finset X} (subset : smaller ⊆ columns)
    (membership : I → X → Bool) {a d : ℕ} (bound : DualTraceBound columns membership a d) :
    DualTraceBound smaller membership a d := by
  intro rows
  exact (Finset.card_le_card (Finset.image_subset_image subset)).trans (bound rows)

public theorem dualTraceBound_of_shattered_card {I X : Type*} [DecidableEq I]
    (columns : Finset X) (membership : I → X → Bool) (d : ℕ)
    (dimension : ∀ rows, (dualTraces columns rows membership).Shatters rows → rows.card ≤ d) :
    DualTraceBound columns membership (d + 1) d := by
  classical
  intro sample
  let embed : sample ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  let family : Finset (Finset sample) :=
    dualTraces columns Finset.univ (fun (i : sample) x ↦ membership i.val x)
  have trace_map (s : Finset sample) (x : X) :
      (s.filter (fun i ↦ membership i.val x = true)).map embed =
        (s.map embed).filter (fun i ↦ membership i x = true) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨j, ⟨hj, bit⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, bit⟩
    · rintro ⟨⟨j, hj, rfl⟩, bit⟩
      exact ⟨j, ⟨hj, bit⟩, rfl⟩
  have ground : (Finset.univ : Finset sample).map embed = sample := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact j.property
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  have count : (dualTraces columns sample membership).card = family.card := by
    let mapTrace : Finset sample ↪ Finset I := ⟨Finset.map embed, Finset.map_injective embed⟩
    have equality : family.map mapTrace = dualTraces columns sample membership := by
      simp only [family, dualTraces, Finset.map_eq_image, Finset.image_image]
      congr 1
      funext x
      change (Finset.univ.filter (fun i : sample ↦ membership i.val x = true)).map embed =
        sample.filter (fun i ↦ membership i x = true)
      rw [trace_map, ground]
    rw [← equality, Finset.card_map]
  have dim_bound : family.vcDim ≤ d := by
    apply Finset.sup_le
    intro s hs
    have shattered := Finset.mem_shatterer.mp hs
    have transported : (dualTraces columns (s.map embed) membership).Shatters (s.map embed) := by
      apply Finset.shatters_of_forall_subset
      intro t ht
      let u := s.filter (fun j ↦ embed j ∈ t)
      have mapped : u.map embed = t := by
        ext i
        constructor
        · intro hi
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
          exact (Finset.mem_filter.mp hj).2
        · intro hi
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp (ht hi)
          exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hi⟩, rfl⟩
      obtain ⟨v, hv, hcut⟩ := shattered (Finset.filter_subset _ _ : u ⊆ s)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      apply Finset.mem_image.mpr
      refine ⟨x, hx, ?_⟩
      rw [← trace_map, ← mapped]
      congr 1
      refine Eq.trans ?_ hcut
      ext j
      simp
    simpa only [Finset.card_map] using dimension (s.map embed) transported
  rw [count]
  calc
    family.card ≤ family.shatterer.card := Finset.card_le_card_shatterer _
    _ ≤ ∑ k ∈ Finset.Iic family.vcDim, sample.card.choose k := by
      simpa only [Fintype.card_coe] using Finset.card_shatterer_le_sum_vcDim (𝒜 := family)
    _ ≤ ∑ k ∈ Finset.Iic d, sample.card.choose k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hk).trans dim_bound))
        (fun _ _ _ ↦ Nat.zero_le _)
    _ ≤ ∑ _k ∈ Finset.Iic d, (sample.card + 1) ^ d := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      exact (Nat.choose_le_pow _ _).trans
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Finset.mem_Iic.mp hk)))
    _ = _ := by simp

@[expose] public noncomputable def lastTickBit {V : Type*} (G : SimpleGraph V)
    (types : Set V) (ticks : ℕ) (i x : V) : Bool := by
  classical
  exact decide (HasTypedLastTick G types x i ticks)

@[expose] public def LastTickDimensionFour {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  ∀ (types : Set V) (ticks : ℕ) (columns rows : Finset V),
    (dualTraces columns rows (lastTickBit G types ticks)).Shatters rows → rows.card ≤ 4

public theorem signedTypedBallBit_eq_lastTickBit {V : Type*} (G : SimpleGraph V)
    (types : Set V) {r : ℤ} (positive : 0 < r) (i x : V) :
    (open Classical in decide (x ∈ signedTypedBall G types r i)) =
      lastTickBit G types (r - 1).toNat i x := by
  classical
  apply Bool.eq_iff_iff.mpr
  have reverse : x ∈ signedTypedBall G types r i ↔
      HasTypedLastTick G types x i (r - 1).toNat := by
    simp only [signedTypedBall, Set.mem_ofPred_eq, positive, true_and]
    exact hasTypedFirstTick_iff_hasTypedLastTick_reverse
  exact ⟨fun h ↦ decide_eq_true (reverse.mp (of_decide_eq_true h)),
    fun h ↦ decide_eq_true (reverse.mpr (of_decide_eq_true h))⟩

public theorem dualTraceBound_of_diagonal {V : Type*} [DecidableEq V]
    (columns : Finset V) (bit : V → V → Bool)
    (diagonal : ∀ i x, bit i x = true → i = x) : DualTraceBound columns bit 1 1 := by
  intro sample
  have included : dualTraces columns sample bit ⊆ insert ∅ (sample.image (fun i ↦ ({i} : Finset V))) := by
    intro trace h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
    by_cases hit : x ∈ sample ∧ bit x x = true
    · apply Finset.mem_insert_of_mem
      refine Finset.mem_image.mpr ⟨x, hit.1, ?_⟩
      ext i
      simp only [Finset.mem_singleton, Finset.mem_filter]
      exact ⟨fun e ↦ e ▸ hit, fun h ↦ diagonal i x h.2⟩
    · apply Finset.mem_insert.mpr
      left
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hs, hb⟩ := Finset.mem_filter.mp hi
      have eq := diagonal i x hb
      subst i
      exact hit ⟨hs, hb⟩
  simpa using (Finset.card_le_card included).trans
    (Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right Finset.card_image_le 1))

public theorem signedTypedBall_dualTraceBound {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (dimension : LastTickDimensionFour G)
    (types : Set V) (r : ℤ) (columns : Finset V) :
    DualTraceBound columns (fun i x ↦ open Classical in decide (x ∈ signedTypedBall G types r i))
      5 4 := by
  classical
  by_cases positive : 0 < r
  · have equality : (fun i x ↦ decide (x ∈ signedTypedBall G types r i)) =
        lastTickBit G types (r - 1).toNat := by
      funext i x
      exact signedTypedBallBit_eq_lastTickBit G types positive i x
    rw [equality]
    exact dualTraceBound_of_shattered_card columns _ 4 (dimension types _ columns)
  · have linear := dualTraceBound_of_diagonal columns
      (fun i x ↦ decide (x ∈ signedTypedBall G types r i)) (fun i x h ↦ by
        have inside := of_decide_eq_true h
        exact (positive inside.1).elim)
    intro sample
    refine (linear sample).trans ?_
    simpa only [one_mul, pow_one] using
      (Nat.pow_le_pow_right (Nat.succ_pos sample.card) (show 1 ≤ 4 by decide)).trans
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 5))

public theorem roundBallBit_dualTraceBound {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (dimension : LastTickDimensionFour G) (kind : V → ℕ)
    (r : ℤ) (columns : Finset V) (tag : RoundRowFamily) :
    DualTraceBound columns (roundBallBit G kind r tag) 5 4 := by
  classical
  cases tag with
  | typed t => exact signedTypedBall_dualTraceBound G dimension {v | kind v + 1 = t} r columns
  | cumulative t => exact signedTypedBall_dualTraceBound G dimension {v | kind v < t} r columns
  | previousFull =>
    by_cases positive : 0 < r - 1
    · have equality : roundBallBit G kind r .previousFull =
          (fun i x ↦ decide (x ∈ signedTypedBall G Set.univ (r - 1) i)) := by
        funext i x
        apply Bool.eq_iff_iff.mpr
        have same : x ∈ signedBall G (r - 1) i ↔ x ∈ signedTypedBall G Set.univ (r - 1) i := by
          have allTypes : {v : V | (fun _ : V ↦ 0) v < 1} = Set.univ := by ext; simp
          rw [← roundBallRow_allTypes G (fun _ ↦ 0) (σ := 1) (by simp) positive i]
          change x ∈ signedTypedBall G {v : V | (fun _ : V ↦ 0) v < 1} (r - 1) i ↔ _
          rw [allTypes]
        exact ⟨fun h ↦ decide_eq_true (same.mp (of_decide_eq_true h)),
          fun h ↦ decide_eq_true (same.mpr (of_decide_eq_true h))⟩
      rw [equality]
      exact signedTypedBall_dualTraceBound G dimension Set.univ _ columns
    · have linear := dualTraceBound_of_diagonal columns (roundBallBit G kind r .previousFull)
        (fun i x h ↦ by
          have inside : x ∈ signedBall G (r - 1) i := of_decide_eq_true h
          have nonneg := inside.1
          have zero : r - 1 = 0 := le_antisymm (le_of_not_gt positive) nonneg
          rw [zero, signedBall_zero] at inside
          exact (Set.mem_singleton_iff.mp inside).symm)
      intro sample
      refine (linear sample).trans ?_
      simpa only [one_mul, pow_one] using
        (Nat.pow_le_pow_right (Nat.succ_pos sample.card) (show 1 ≤ 4 by decide)).trans
          (Nat.le_mul_of_pos_left _ (by decide : 0 < 5))

#print axioms dualTraces_combine_le
#print axioms dualTraceBound_combine
#print axioms auxiliaryRound_dualTraceBound
#print axioms dualTraceBound_taggedPair
#print axioms dualTraceBound_restrictColumns
#print axioms dualTraceBound_of_shattered_card
#print axioms signedTypedBallBit_eq_lastTickBit
#print axioms dualTraceBound_of_diagonal
#print axioms signedTypedBall_dualTraceBound
#print axioms roundBallBit_dualTraceBound

end BaselineAudit
