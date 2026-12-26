module

public import Section74SampledDescriptorAudit
import all GlobalRestrictionAudit

namespace BaselineAudit

public structure DenseLabelState where
  next : ℕ
  labels : ℕ → Option ℕ

public structure DenseLabelState.Valid (s : DenseLabelState) : Prop where
  bound : ∀ k c, s.labels k = some c → c < s.next
  injective : ∀ a b c, s.labels a = some c → s.labels b = some c → a = b

@[expose] public def DenseLabelState.empty : DenseLabelState := ⟨0, fun _ ↦ none⟩

@[expose] public def DenseLabelState.insert (s : DenseLabelState) (k : ℕ) : DenseLabelState :=
  match s.labels k with
  | some _ => s
  | none => ⟨s.next + 1, Function.update s.labels k (some s.next)⟩

private theorem DenseLabelState.insert_valid {s : DenseLabelState} (valid : s.Valid) (k : ℕ) :
    (s.insert k).Valid := by
  cases h : s.labels k with
  | some c => simpa only [insert, h] using valid
  | none =>
    simp only [insert, h]
    constructor
    · intro a c ha
      change Function.update s.labels k (some s.next) a = some c at ha
      change c < s.next + 1
      by_cases eq : a = k
      · subst a
        simp at ha
        omega
      · rw [Function.update_of_ne eq] at ha
        exact (valid.bound a c ha).trans (Nat.lt_succ_self _)
    · intro a b c ha hb
      change Function.update s.labels k (some s.next) a = some c at ha
      change Function.update s.labels k (some s.next) b = some c at hb
      by_cases ea : a = k
      · subst a
        by_cases eb : b = k
        · exact eb.symm
        · rw [Function.update_self] at ha
          rw [Function.update_of_ne eb] at hb
          have fit := valid.bound b c hb
          simp at ha
          omega
      · rw [Function.update_of_ne ea] at ha
        by_cases eb : b = k
        · subst b
          rw [Function.update_self] at hb
          have fit := valid.bound a c ha
          simp at hb
          omega
        · rw [Function.update_of_ne eb] at hb
          exact valid.injective a b c ha hb

private theorem DenseLabelState.insert_keeps (s : DenseLabelState) (k a c : ℕ)
    (found : s.labels a = some c) : (s.insert k).labels a = some c := by
  cases h : s.labels k with
  | some v => simpa only [insert, h] using found
  | none =>
    have ne : a ≠ k := by
      intro eq
      subst a
      rw [found] at h
      contradiction
    simpa only [insert, h, Function.update_of_ne ne] using found

private theorem DenseLabelState.insert_defined (s : DenseLabelState) (k : ℕ) :
    ∃ c, (s.insert k).labels k = some c := by
  cases h : s.labels k with
  | some c => exact ⟨c, by simp only [insert, h]⟩
  | none => exact ⟨s.next, by simp [insert, h]⟩

private theorem DenseLabelState.insert_next_le (s : DenseLabelState) (k : ℕ) :
    (s.insert k).next ≤ s.next + 1 := by
  cases h : s.labels k <;> simp [insert, h]

@[expose] public def DenseLabelState.collect (s : DenseLabelState) (keys : List ℕ) : DenseLabelState :=
  keys.foldl DenseLabelState.insert s

public theorem DenseLabelState.collect_spec (s : DenseLabelState) (keys : List ℕ) (valid : s.Valid) :
    let out := s.collect keys
    out.Valid ∧ out.next ≤ s.next + keys.length ∧
    (∀ a c, s.labels a = some c → out.labels a = some c) ∧
    (∀ k ∈ keys, ∃ c, out.labels k = some c) := by
  induction keys generalizing s with
  | nil => exact ⟨valid, by simp [collect], fun _ _ h ↦ h, by simp⟩
  | cons k ks ih =>
    let t := s.insert k
    obtain ⟨ok, bound, retained, seen⟩ := ih t (DenseLabelState.insert_valid valid k)
    have inc := s.insert_next_le k
    change (t.collect ks).Valid ∧ (t.collect ks).next ≤ s.next + (k :: ks).length ∧ _ ∧ _
    refine ⟨ok, ?_, ?_, ?_⟩
    · change (t.collect ks).next ≤ t.next + ks.length at bound
      change t.next ≤ s.next + 1 at inc
      simp only [List.length_cons]
      omega
    · intro a c found
      exact retained a c (s.insert_keeps k a c found)
    · intro a ha
      rcases List.mem_cons.mp ha with eq | ht
      · subst a
        obtain ⟨c, hc⟩ := s.insert_defined k
        exact ⟨c, retained k c hc⟩
      · exact seen a ht

@[expose] public def numberRefinementKeys {n : ℕ} (key : Fin n → ℕ) : Fin n → ℕ :=
  let table := DenseLabelState.empty.collect ((List.finRange n).map key)
  fun x ↦ (table.labels (key x)).getD 0

public theorem numberRefinementKeys_spec {n : ℕ} (key : Fin n → ℕ) :
    (∀ x, numberRefinementKeys key x < n) ∧
    (∀ x y, numberRefinementKeys key x = numberRefinementKeys key y ↔ key x = key y) := by
  let keys := (List.finRange n).map key
  let table := DenseLabelState.empty.collect keys
  have e : DenseLabelState.empty.Valid := by constructor <;> simp [DenseLabelState.empty]
  obtain ⟨valid, size, _, seen⟩ := DenseLabelState.empty.collect_spec keys e
  have cap : table.next ≤ n := by simpa [table, keys, DenseLabelState.empty] using size
  have present (x : Fin n) : ∃ c, table.labels (key x) = some c :=
    seen (key x) (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩)
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨c, hc⟩ := present x
    change (table.labels (key x)).getD 0 < n
    rw [hc, Option.getD_some]
    exact (valid.bound _ _ hc).trans_le cap
  · intro x y
    change (table.labels (key x)).getD 0 = (table.labels (key y)).getD 0 ↔ key x = key y
    constructor
    · obtain ⟨a, ha⟩ := present x
      obtain ⟨b, hb⟩ := present y
      rw [ha, hb, Option.getD_some, Option.getD_some]
      intro same
      exact valid.injective _ _ a ha (same ▸ hb)
    · intro eq
      rw [eq]

@[expose] public def signatureRefinementKey (old : ℕ) (bit : Bool) : ℕ :=
  2 * old + bit.toNat

public theorem signatureRefinementKey_lt {n old : ℕ} (fit : old < n) (b : Bool) :
    signatureRefinementKey old b < 2 * n := by
  cases b <;> simp [signatureRefinementKey] <;> omega

private theorem signatureRefinementKey_eq {a b : ℕ} {x y : Bool} :
    signatureRefinementKey a x = signatureRefinementKey b y ↔ a = b ∧ x = y := by
  cases x <;> cases y <;> simp [signatureRefinementKey] <;> omega

@[expose] public def signatureRefinementLabels {m n : ℕ} (rows : Fin m → Fin n → Bool) :
    List (Fin m) → Fin n → ℕ
  | [] => fun _ ↦ 0
  | i :: rest =>
    numberRefinementKeys (fun x ↦ signatureRefinementKey (signatureRefinementLabels rows rest x) (rows i x))

public theorem signatureRefinementLabels_spec {m n : ℕ} (rows : Fin m → Fin n → Bool)
    (indices : List (Fin m)) :
    (∀ x, signatureRefinementLabels rows indices x < n) ∧
    (∀ x y, signatureRefinementLabels rows indices x = signatureRefinementLabels rows indices y ↔
      indices.map (fun i ↦ rows i x) = indices.map (fun i ↦ rows i y)) := by
  induction indices with
  | nil => exact ⟨fun x ↦ (Nat.zero_le x.val).trans_lt x.isLt, fun _ _ ↦ by simp [signatureRefinementLabels]⟩
  | cons i rest ih =>
    let key (x : Fin n) := signatureRefinementKey (signatureRefinementLabels rows rest x) (rows i x)
    obtain ⟨fit, eq⟩ := numberRefinementKeys_spec key
    refine ⟨fit, fun x y ↦ ?_⟩
    change numberRefinementKeys key x = numberRefinementKeys key y ↔ _
    simp only [eq, key, signatureRefinementKey_eq, ih.2, List.map_cons, List.cons.injEq, and_comm]

@[expose] public def sampledSignatureIdentifier {m n : ℕ} (sample : Fin m → Bool)
    (rows : Fin m → Fin n → Bool) : Fin n → ℕ :=
  signatureRefinementLabels rows ((List.finRange m).filter sample)

public theorem sampledSignatureIdentifier_spec {m n : ℕ} (sample : Fin m → Bool)
    (rows : Fin m → Fin n → Bool) :
    (∀ x, sampledSignatureIdentifier sample rows x < n) ∧
    (∀ x y, sampledSignatureIdentifier sample rows x = sampledSignatureIdentifier sample rows y ↔
      SameSignature sample rows x y) := by
  obtain ⟨fit, exactEq⟩ := signatureRefinementLabels_spec rows ((List.finRange m).filter sample)
  exact ⟨fit, fun x y ↦ (exactEq x y).trans (sampleSignature_eq_iff sample rows x y)⟩

public theorem sampledIdentifier_nestedOrder_respects {m n : ℕ} (coarse fine : Fin m → Bool)
    (rows : Fin m → Fin n → Bool) (order : Fin n → Fin n)
    (nested : ∀ i, coarse i = true → fine i = true)
    (sorted : Monotone (fun rank ↦ toLex
      (sampledSignatureIdentifier coarse rows (order rank),
       sampledSignatureIdentifier fine rows (order rank)))) :
    Respects coarse (fun i x ↦ rows i (order x)) ∧
      Respects fine (fun i x ↦ rows i (order x)) := by
  let lo := sampledSignatureIdentifier coarse rows
  let hi := sampledSignatureIdentifier fine rows
  let pair (x : Fin n) : ℕ ×ₗ ℕ := toLex (lo x, hi x)
  have lowEq := (sampledSignatureIdentifier_spec coarse rows).2
  have highEq := (sampledSignatureIdentifier_spec fine rows).2
  constructor
  · intro a b c ab bc same
    have ends : lo (order a) = lo (order c) := (lowEq _ _).mpr same
    have ab' : lo (order a) ≤ lo (order b) := Prod.Lex.monotone_fst_ofLex (sorted ab)
    have bc' : lo (order b) ≤ lo (order c) := Prod.Lex.monotone_fst_ofLex (sorted bc)
    exact (lowEq _ _).mp (le_antisymm ab' (bc'.trans ends.ge))
  · intro a b c ab bc same
    have fineEq : hi (order a) = hi (order c) := (highEq _ _).mpr same
    have coarseEq : lo (order a) = lo (order c) := (lowEq _ _).mpr (fun i h ↦ same i (nested i h))
    have ends : pair (order a) = pair (order c) := by simp only [pair, coarseEq, fineEq]
    have eq : pair (order a) = pair (order b) :=
      le_antisymm (sorted ab) ((sorted bc).trans ends.ge)
    exact (highEq _ _).mp (congrArg (fun k : ℕ ×ₗ ℕ ↦ (ofLex k).2) eq)

#print axioms DenseLabelState.collect_spec
#print axioms sampledSignatureIdentifier_spec
#print axioms sampledIdentifier_nestedOrder_respects

end BaselineAudit
