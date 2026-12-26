module

public import Section74DescriptorBuildAudit
import all GlobalRestrictionAudit

namespace BaselineAudit

public inductive SignatureRunChain : ℕ → ℕ → List SignatureRun → Prop where
  | nil (a : ℕ) : SignatureRunChain a a []
  | cons {a z : ℕ} {r : SignatureRun} {tail : List SignatureRun}
      (start : r.start = a) (positive : a < r.stop)
      (different : tail.head?.map SignatureRun.key ≠ some r.key)
      (rest : SignatureRunChain r.stop z tail) : SignatureRunChain a z (r :: tail)

private theorem signatureRunsFrom_headKey (r : SignatureRun) (keys : List ℕ) :
    (signatureRunsFrom r keys).head?.map SignatureRun.key = some r.key := by
  induction keys generalizing r with
  | nil => rfl
  | cons v vs ih =>
    simp only [signatureRunsFrom]
    split
    · exact ih _
    · rfl

private theorem signatureRunsFrom_chain (r : SignatureRun) (keys : List ℕ)
    (positive : r.start < r.stop) :
    SignatureRunChain r.start (r.stop + keys.length) (signatureRunsFrom r keys) := by
  induction keys generalizing r with
  | nil => exact .cons rfl positive (by simp) (.nil _)
  | cons v vs ih =>
    simp only [signatureRunsFrom, List.length_cons]
    have endpoint : r.stop + (vs.length + 1) = r.stop + 1 + vs.length := by omega
    rw [endpoint]
    split
    · exact ih { r with stop := r.stop + 1 } (by dsimp; omega)
    · rename_i changeKey
      apply SignatureRunChain.cons rfl positive
      · rw [signatureRunsFrom_headKey]
        simpa using changeKey
      · exact ih ⟨v, r.stop, r.stop + 1⟩ (Nat.lt_succ_self _)

public theorem signatureRuns_chain (keys : List ℕ) :
    SignatureRunChain 0 keys.length (signatureRuns keys) := by
  cases keys with
  | nil => exact .nil _
  | cons v vs =>
    simpa only [signatureRuns, List.length_cons, Nat.add_comm] using
      signatureRunsFrom_chain ⟨v, 0, 1⟩ vs Nat.zero_lt_one

public theorem SignatureRunChain.bounds {a z : ℕ} {runs : List SignatureRun}
    (chain : SignatureRunChain a z runs) :
    a ≤ z ∧ ∀ r ∈ runs, a ≤ r.start ∧ r.start < r.stop ∧ r.stop ≤ z := by
  induction chain with
  | nil => simp
  | cons start positive _ _ ih =>
    refine ⟨positive.le.trans ih.1, ?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with eq | member
    · rw [eq, start]
      exact ⟨le_rfl, positive, ih.1⟩
    · obtain ⟨low, pos, high⟩ := ih.2 s member
      exact ⟨positive.le.trans low, pos, high⟩

public theorem SignatureRunChain.covers {a z x : ℕ} {runs : List SignatureRun}
    (chain : SignatureRunChain a z runs) (lower : a ≤ x) (upper : x < z) :
    ∃ r ∈ runs, r.start ≤ x ∧ x < r.stop := by
  induction chain with
  | nil => omega
  | @cons a z r tail start positive _ _ ih =>
    by_cases before : x < r.stop
    · exact ⟨r, by simp, start ▸ lower, before⟩
    · obtain ⟨s, hs, low, high⟩ := ih (by omega) upper
      exact ⟨s, by simp [hs], low, high⟩

public theorem SignatureRunChain.ordered {a z : ℕ} {runs : List SignatureRun}
    (chain : SignatureRunChain a z runs) :
    runs.Pairwise (fun a b ↦ a.stop ≤ b.start) := by
  induction chain with
  | nil => simp
  | cons _ _ _ rest ih =>
    exact List.pairwise_cons.mpr ⟨fun r hr ↦ (rest.bounds.2 r hr).1, ih⟩

private theorem SignatureRunChain.expand_getElem? {a z x : ℕ} {runs : List SignatureRun}
    (chain : SignatureRunChain a z runs) {r : SignatureRun} (hr : r ∈ runs)
    (low : r.start ≤ x) (high : x < r.stop) :
    (expandSignatureRuns runs)[x - a]? = some r.key := by
  induction chain with
  | nil => simp at hr
  | @cons a z head tail start positive diff rest ih =>
    change (List.replicate (head.stop - head.start) head.key ++ expandSignatureRuns tail)[x - a]? = _
    rcases List.mem_cons.mp hr with eq | ht
    · subst r
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
      simp [show x - a < head.stop - head.start by omega]
    · have h := (rest.bounds.2 r ht).1
      rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
      rw [show x - a - (head.stop - head.start) = x - head.stop by omega]
      exact ih ht

public theorem signatureRuns_getElem? (keys : List ℕ) {r : SignatureRun}
    (hr : r ∈ signatureRuns keys) {x : ℕ} (low : r.start ≤ x) (high : x < r.stop) :
    keys[x]? = some r.key := by
  have h := (signatureRuns_chain keys).expand_getElem? hr low high
  simpa only [expandSignatureRuns_scan, Nat.sub_zero] using h

public def ContiguousSignatureKeys (keys : List ℕ) : Prop :=
  ∀ a b c key : ℕ, a ≤ b → b ≤ c → keys[a]? = some key → keys[c]? = some key →
    keys[b]? = some key

private theorem SignatureRunChain.nodup_keys {a z : ℕ} {runs : List SignatureRun}
    (chain : SignatureRunChain a z runs) (keys : List ℕ) (contiguous : ContiguousSignatureKeys keys)
    (agrees : ∀ r ∈ runs, ∀ x, r.start ≤ x → x < r.stop → keys[x]? = some r.key) :
    (runs.map SignatureRun.key).Nodup := by
  induction chain with
  | nil => simp
  | @cons a z r tail start positive different rest ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro duplicated
      obtain ⟨s, hs, same⟩ := List.mem_map.mp duplicated
      cases rest with
      | nil => simp at hs
      | @cons a' z' next later nextStart nextPositive _ laterChain =>
        have sep : next.key ≠ r.key := by simpa using different
        have laterBound := (SignatureRunChain.cons nextStart nextPositive
          (by assumption) laterChain).bounds.2 s hs
        have first := agrees r (by simp) r.start le_rfl (by omega)
        have last := agrees s (by simp [hs]) s.start le_rfl laterBound.2.1
        have middle := agrees next (by simp) r.stop (by omega) (by omega)
        rw [same] at last
        exact sep (Option.some.inj (middle.symm.trans
          (contiguous r.start r.stop s.start r.key (by omega) laterBound.1 first last)))
    · exact ih (fun s hs ↦ agrees s (by simp [hs]))

public theorem signatureRuns_nodup_keys (keys : List ℕ) (contiguous : ContiguousSignatureKeys keys) :
    ((signatureRuns keys).map SignatureRun.key).Nodup :=
  (signatureRuns_chain keys).nodup_keys keys contiguous
    (fun _ hr _ lo hi ↦ signatureRuns_getElem? keys hr lo hi)

@[expose] public def rankedSignatureKeys {n : ℕ} (identifier : Fin n → ℕ)
    (order : Fin n ≃ Fin n) : List ℕ :=
  (List.finRange n).map (fun rank ↦ identifier (order.symm rank))

@[simp] public theorem rankedSignatureKeys_length {n : ℕ} (identifier : Fin n → ℕ)
    (order : Fin n ≃ Fin n) : (rankedSignatureKeys identifier order).length = n := by
  simp [rankedSignatureKeys]

public theorem rankedSignatureKeys_at {n : ℕ} (identifier : Fin n → ℕ)
    (order : Fin n ≃ Fin n) (rank : Fin n) :
    (rankedSignatureKeys identifier order)[rank.val]? = some (identifier (order.symm rank)) := by
  simp [rankedSignatureKeys]

public theorem contiguous_rankedSignatureKeys {m n : ℕ} (sample : Fin m → Bool)
    (rows : Fin m → Fin n → Bool) (identifier : Fin n → ℕ) (order : Fin n ≃ Fin n)
    (exactKey : ∀ x y, identifier x = identifier y ↔ SameSignature sample rows x y)
    (respects : Respects sample (fun i x ↦ rows i (order.symm x))) :
    ContiguousSignatureKeys (rankedSignatureKeys identifier order) := by
  intro a b c key ab bc left right
  have cn : c < n := by
    have hc := List.getElem?_eq_some_iff.mp right
    simpa only [rankedSignatureKeys_length] using hc.1
  let x : Fin n := ⟨a, (ab.trans bc).trans_lt cn⟩
  let y : Fin n := ⟨b, bc.trans_lt cn⟩
  let z : Fin n := ⟨c, cn⟩
  have leftKey : identifier (order.symm x) = key :=
    Option.some.inj ((rankedSignatureKeys_at identifier order x).symm.trans left)
  have rightKey : identifier (order.symm z) = key :=
    Option.some.inj ((rankedSignatureKeys_at identifier order z).symm.trans right)
  have agree := (exactKey _ _).mp (leftKey.trans rightKey.symm)
  have middle := respects x y z ab bc agree
  exact (rankedSignatureKeys_at identifier order y).trans
    (congrArg some (((exactKey _ _).mpr middle).symm.trans leftKey))

private theorem eq_of_runKey_eq {runs : List SignatureRun}
    (unique : (runs.map SignatureRun.key).Nodup) {r s : SignatureRun}
    (hr : r ∈ runs) (hs : s ∈ runs) (same : r.key = s.key) : r = s := by
  have pairs : runs.Pairwise (fun u v ↦ u.key ≠ v.key) := List.pairwise_map.mp unique
  obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp hs
  rcases lt_trichotomy i j with low | equal | high
  · exact False.elim ((List.pairwise_iff_getElem.mp pairs i j hi hj low)
      (by simpa only [ei, ej] using same))
  · subst j
    exact ei.symm.trans ej
  · exact False.elim ((List.pairwise_iff_getElem.mp pairs j i hj hi high)
      (by simpa only [ei, ej] using same.symm))

private theorem rankedRun_interval_iff {n : ℕ} (identifier : Fin n → ℕ)
    (order : Fin n ≃ Fin n) (contiguous : ContiguousSignatureKeys (rankedSignatureKeys identifier order))
    {r : SignatureRun} (hr : r ∈ signatureRuns (rankedSignatureKeys identifier order)) (x : Fin n) :
    r.start ≤ (order x).val ∧ (order x).val < r.stop ↔ identifier x = r.key := by
  let keys := rankedSignatureKeys identifier order
  have read : keys[(order x).val]? = some (identifier x) := by
    simpa only [keys, Equiv.symm_apply_apply] using rankedSignatureKeys_at identifier order (order x)
  constructor
  · rintro ⟨lo, hi⟩
    exact Option.some.inj (read.symm.trans (signatureRuns_getElem? keys hr lo hi))
  · intro same
    have inside : (order x).val < keys.length := by simp [keys]
    obtain ⟨s, hs, lo, hi⟩ := (signatureRuns_chain keys).covers (Nat.zero_le _) inside
    have equal : r.key = s.key := Option.some.inj
      ((same ▸ read).symm.trans (signatureRuns_getElem? keys hs lo hi))
    have eq := eq_of_runKey_eq (signatureRuns_nodup_keys keys contiguous) hr hs equal
    simpa only [eq] using And.intro lo hi

public theorem exists_rankedSignatureDescriptorPartition {m n : ℕ}
    (sample : Fin m → Bool) (rows : Fin m → Fin n → Bool) (identifier : Fin n → ℕ)
    (source target : Fin n ≃ Fin n)
    (exactKey : ∀ x y, identifier x = identifier y ↔ SameSignature sample rows x y)
    (srcRespects : Respects sample (fun i x ↦ rows i (source.symm x)))
    (dstRespects : Respects sample (fun i x ↦ rows i (target.symm x))) :
    let ss := signatureRuns (rankedSignatureKeys identifier source)
    let ts := signatureRuns (rankedSignatureKeys identifier target)
    ((ss.map SignatureRun.key).Nodup) ∧
    ∃ joined : List (ℕ × RowBlock), ∃ members : RowBlock → Finset (Fin n),
      ts = targetSignatureRecords joined ∧
      (∀ k b, (k, b) ∈ joined →
        ∃ r ∈ ss, r.key = k ∧ r.start = b.sourceLo ∧ r.stop = b.sourceHi) ∧
      RowBlockPartition source target (joined.map Prod.snd) members := by
  let ss := signatureRuns (rankedSignatureKeys identifier source)
  let ts := signatureRuns (rankedSignatureKeys identifier target)
  have src := contiguous_rankedSignatureKeys sample rows identifier source exactKey srcRespects
  have dst := contiguous_rankedSignatureKeys sample rows identifier target exactKey dstRespects
  have sourceChain : SignatureRunChain 0 n ss := by
    simpa [ss] using signatureRuns_chain (rankedSignatureKeys identifier source)
  have targetChain : SignatureRunChain 0 n ts := by
    simpa [ts] using signatureRuns_chain (rankedSignatureKeys identifier target)
  have sourceRun (r : {r // r ∈ ts}) : ∃ q ∈ ss, q.key = r.val.key := by
    have bounds := targetChain.bounds.2 r.val r.property
    let x := target.symm ⟨r.val.start, bounds.2.1.trans_le bounds.2.2⟩
    have pos : (target x).val = r.val.start := by simp [x]
    have id := (rankedRun_interval_iff identifier target dst r.property x).mp
      (by rw [pos]; exact ⟨le_rfl, bounds.2.1⟩)
    obtain ⟨q, hq, low, high⟩ := sourceChain.covers (Nat.zero_le (source x).val) (source x).isLt
    exact ⟨q, hq, ((rankedRun_interval_iff identifier source src hq x).mp ⟨low, high⟩).symm.trans id⟩
  choose find findMem findKey using sourceRun
  let block (r : {r // r ∈ ts}) : RowBlock := ⟨(find r).start, (find r).stop, r.val.start, r.val.stop⟩
  let joined := ts.attach.map (fun r ↦ (r.val.key, block r))
  let members (b : RowBlock) := Finset.univ.filter (fun x : Fin n ↦
    b.destLo ≤ (target x).val ∧ (target x).val < b.destHi)
  have attachMem : ∀ r : {r // r ∈ ts}, r ∈ ts.attach := List.mem_attach ts
  have blocksEq : joined.map Prod.snd = ts.attach.map block := by simp [joined, List.map_map, Function.comp_def]
  refine ⟨signatureRuns_nodup_keys _ src, joined, members, ?_, ?_, ?_⟩
  · change ts = targetSignatureRecords joined
    simp [targetSignatureRecords, joined, block, List.map_map, Function.comp_def]
  · intro k b h
    obtain ⟨r, _, eq⟩ := List.mem_map.mp h
    cases eq
    exact ⟨find r, findMem r, findKey r, rfl, rfl⟩
  · rw [blocksEq]
    have inClass (r : {r // r ∈ ts}) (x : Fin n) :
        x ∈ members (block r) ↔ identifier x = r.val.key := by
      simpa [members, block] using rankedRun_interval_iff identifier target dst r.property x
    constructor
    · intro b hb
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hb
      exact (sourceChain.bounds.2 _ (findMem r)).2.1.le
    · intro b hb
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hb
      exact (sourceChain.bounds.2 _ (findMem r)).2.2
    · intro b hb
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hb
      exact (targetChain.bounds.2 _ r.property).2.1.le
    · intro b hb
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hb
      exact (targetChain.bounds.2 _ r.property).2.2
    · intro b hb x
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hb
      rw [inClass, ← findKey r]
      exact (rankedRun_interval_iff identifier source src (findMem r) x).symm
    · intro b _ x
      simp [members]
    · apply List.pairwise_map.mpr
      have attached : (ts.attach.map Subtype.val).Pairwise (fun a b ↦ a.stop ≤ b.start) := by
        rw [List.attach_map_subtype_val]
        exact targetChain.ordered
      exact List.pairwise_map.mp attached
    · intro x
      obtain ⟨r, hr, lo, hi⟩ := targetChain.covers (Nat.zero_le (target x).val) (target x).isLt
      let entry : {r // r ∈ ts} := ⟨r, hr⟩
      exact ⟨block entry, List.mem_map.mpr ⟨entry, attachMem entry, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lo, hi⟩⟩

#print axioms signatureRuns_chain
#print axioms signatureRuns_getElem?
#print axioms signatureRuns_nodup_keys
#print axioms contiguous_rankedSignatureKeys
#print axioms exists_rankedSignatureDescriptorPartition

end BaselineAudit
