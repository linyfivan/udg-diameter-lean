module

public import Section74SignatureRunSemantics

namespace BaselineAudit

open UDG.Ram

private theorem runKey_mem_iff {n : ℕ} (identifier : Fin n → ℕ) (order : Fin n ≃ Fin n)
    (key : ℕ) :
    key ∈ (signatureRuns (rankedSignatureKeys identifier order)).map SignatureRun.key ↔
      ∃ x : Fin n, identifier x = key := by
  let keys := rankedSignatureKeys identifier order
  have chain : SignatureRunChain 0 n (signatureRuns keys) := by
    simpa [keys] using signatureRuns_chain keys
  constructor
  · intro h
    obtain ⟨r, hr, same⟩ := List.mem_map.mp h
    have bounds := chain.bounds.2 r hr
    let rank : Fin n := ⟨r.start, bounds.2.1.trans_le bounds.2.2⟩
    have value := signatureRuns_getElem? keys hr le_rfl bounds.2.1
    exact ⟨order.symm rank,
      (Option.some.inj ((rankedSignatureKeys_at identifier order rank).symm.trans value)).trans same⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨r, hr, low, high⟩ := chain.covers (Nat.zero_le (order x).val) (order x).isLt
    have value := signatureRuns_getElem? keys hr low high
    have read : keys[(order x).val]? = some (identifier x) := by
      simpa only [keys, Equiv.symm_apply_apply] using rankedSignatureKeys_at identifier order (order x)
    exact List.mem_map.mpr ⟨r, hr, Option.some.inj (value.symm.trans read)⟩

public theorem rankedSignatureRuns_length_eq {m n : ℕ} (sample : Fin m → Bool)
    (rows : Fin m → Fin n → Bool) (identifier : Fin n → ℕ) (order : Fin n ≃ Fin n)
    (exactKey : ∀ x y, identifier x = identifier y ↔ SameSignature sample rows x y)
    (respects : Respects sample (fun i x ↦ rows i (order.symm x))) :
    (signatureRuns (rankedSignatureKeys identifier order)).length =
      (Finset.univ.image (sampleSignature sample rows)).card := by
  classical
  let ids := Finset.univ.image identifier
  let runs := signatureRuns (rankedSignatureKeys identifier order)
  have unique : (runs.map SignatureRun.key).Nodup :=
    signatureRuns_nodup_keys _ (contiguous_rankedSignatureKeys sample rows identifier order exactKey respects)
  have idSet : (runs.map SignatureRun.key).toFinset = ids := by
    ext k
    simp [ids, runs, runKey_mem_iff]
  have idLength : runs.length = ids.card := by
    rw [← idSet, List.toFinset_card_of_nodup unique, List.length_map]
  have origin (k : ℕ) (hk : k ∈ ids) : ∃ x : Fin n, identifier x = k := by
    simpa [ids] using hk
  let decode (k : ℕ) : List Bool :=
    if h : k ∈ ids then sampleSignature sample rows (Classical.choose (origin k h)) else []
  have decoded (x : Fin n) : decode (identifier x) = sampleSignature sample rows x := by
    have hx : identifier x ∈ ids := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    simp only [decode, dite_eq_left hx]
    apply (sampleSignature_eq_iff sample rows _ _).mpr
    exact (exactKey _ _).mp (Classical.choose_spec (origin _ hx))
  have image : ids.image decode = Finset.univ.image (sampleSignature sample rows) := by
    ext k
    constructor
    · intro hk
      obtain ⟨id, hid, eq⟩ := Finset.mem_image.mp hk
      obtain ⟨x, hx⟩ := origin id hid
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, (decoded x).symm.trans (hx ▸ eq)⟩
    · intro hk
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hk
      exact Finset.mem_image.mpr ⟨identifier x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩,
        (decoded x).trans hx⟩
  have inj : Set.InjOn decode ↑ids := by
    intro a ha b hb eq
    obtain ⟨x, hx⟩ := origin a ha
    obtain ⟨y, hy⟩ := origin b hb
    rw [← hx, ← hy, decoded, decoded] at eq
    exact hx.symm.trans (((exactKey x y).mpr ((sampleSignature_eq_iff sample rows x y).mp eq)).trans hy)
  exact idLength.trans (by rw [← image, Finset.card_image_of_injOn inj])

@[expose] public def sampledDescriptorSteps (n signatures : ℕ) : ℕ :=
  if n = 0 then 38 else 18 * (n - 1) + 52 * signatures + 44

private theorem scan_cost_eq {n : ℕ} {keys : List ℕ} (len : keys.length = n) :
    signatureScanSteps keys =
      if n = 0 then 3 else 9 * (n - 1) + 7 * (signatureRuns keys).length + 6 := by
  cases keys with
  | nil => simp [signatureScanSteps, ← len]
  | cons k ks =>
    rw [← len]
    simp [signatureScanSteps]

public theorem buildSampledDescriptors_steps {m n w a b i j table p classes : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (sample : Fin m → Bool) (rows : Fin m → Fin n → Bool)
    (identifier : Fin n → ℕ) (source target : Fin n ≃ Fin n)
    (exactKey : ∀ x y, identifier x = identifier y ↔ SameSignature sample rows x y)
    (srcRespects : Respects sample (fun i x ↦ rows i (source.symm x)))
    (dstRespects : Respects sample (fun i x ↦ rows i (target.symm x)))
    (range : ∀ x, identifier x < classes)
    (sourceWords : PositionWords a (rankedSignatureKeys identifier source) σ.memory)
    (targetWords : PositionWords b (rankedSignatureKeys identifier target) σ.memory)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w n)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w b)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w j))) (one : σ.reg 5 = some (.word 1))
    (srcTriples : σ.memory 8 = some (.word (BitVec.ofNat w i)))
    (srcTable : σ.memory 9 = some (.word (BitVec.ofNat w table)))
    (dstTriples : σ.memory 10 = some (.word (BitVec.ofNat w j)))
    (descriptorBase : σ.memory 12 = some (.word (BitVec.ofNat w p)))
    (dstTable : σ.memory 13 = some (.word (BitVec.ofNat w table)))
    (srcCount : σ.memory 14 = some (.word (BitVec.ofNat w n)))
    (srcBase : σ.memory 15 = some (.word (BitVec.ofNat w a)))
    (header : 16 ≤ a) (keyLayout : a + n ≤ b)
    (srcLayout : b + n ≤ i) (dstLayout : i + 3 * n ≤ j)
    (tableLayout : j + 3 * n ≤ table) (outLayout : table + 2 * classes ≤ p)
    (capacity : p + 4 * (Finset.univ.image (sampleSignature sample rows)).card < 2 ^ w) :
    let c := (Finset.univ.image (sampleSignature sample rows)).card
    ∃ (out : Store w) (blocks : List RowBlock) (members : RowBlock → Finset (Fin n)),
      Exec tape scanAndBuildDescriptors σ cursor (sampledDescriptorSteps n c) (.normal out cursor) ∧
      Steps (machineStep scanAndBuildDescriptors.toProgram) tape (σ.at 0) cursor (sampledDescriptorSteps n c)
        (out.at scanAndBuildDescriptors.size) cursor ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 4 * c))) ∧
      RowDescriptorWords out.memory p blocks ∧ blocks.length = c ∧
      RowBlockPartition source target blocks members ∧
      (∀ addr, addr ≠ 11 → OutsidePositions i (3 * c) addr →
        OutsidePositions j (3 * c) addr → OutsidePositions table (2 * classes) addr →
        OutsidePositions p (4 * c) addr → out.memory addr = σ.memory addr) := by
  let c := (Finset.univ.image (sampleSignature sample rows)).card
  let sk := rankedSignatureKeys identifier source
  let tk := rankedSignatureKeys identifier target
  have sl : sk.length = n := rankedSignatureKeys_length identifier source
  have tl : tk.length = n := rankedSignatureKeys_length identifier target
  have sc : (signatureRuns sk).length = c :=
    rankedSignatureRuns_length_eq sample rows identifier source exactKey srcRespects
  have tc : (signatureRuns tk).length = c :=
    rankedSignatureRuns_length_eq sample rows identifier target exactKey dstRespects
  obtain ⟨unique, joined, members, projected, matched, partition⟩ :=
    exists_rankedSignatureDescriptorPartition sample rows identifier source target exactKey srcRespects dstRespects
  have joinedLen : joined.length = c := by
    have h := congrArg List.length projected
    change (signatureRuns tk).length = (targetSignatureRecords joined).length at h
    rw [tc] at h
    simpa only [targetSignatureRecords, List.length_map] using h.symm
  have sourceIds (r : SignatureRun) (hr : r ∈ signatureRuns sk) : r.key < classes := by
    obtain ⟨x, hx⟩ := (runKey_mem_iff identifier source r.key).mp (List.mem_map.mpr ⟨r, hr, rfl⟩)
    exact hx ▸ range x
  have fit (order : Fin n ≃ Fin n) (key : ℕ) (hk : key ∈ rankedSignatureKeys identifier order) :
      key < 2 ^ w := by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hk
    have hr := range (order.symm x)
    omega
  obtain ⟨out, exec, steps, outputReg, words, frame⟩ :=
    scanAndBuildDescriptors_steps (tape := tape) (cursor := cursor) sk tk joined projected unique
      sourceIds matched sourceWords targetWords (fit source) (fit target) (by rw [tl]; exact count)
      input output one srcTriples srcTable dstTriples descriptorBase dstTable (by rw [sl]; exact srcCount)
      srcBase header (by rw [sl]; exact keyLayout) (by rw [tl]; exact srcLayout)
      (by rw [sl]; exact dstLayout) (by rw [tl]; exact tableLayout) outLayout (by rw [joinedLen]; exact capacity)
  have cost : signatureScanSteps tk + signatureScanSteps sk + 15 * (signatureRuns sk).length +
      23 * joined.length + 32 = sampledDescriptorSteps n c := by
    rw [scan_cost_eq sl, scan_cost_eq tl, sc, tc, joinedLen]
    unfold sampledDescriptorSteps
    by_cases zero : n = 0
    · have empty : sk = [] := List.eq_nil_of_length_eq_zero (sl.trans zero)
      have cz : c = 0 := by rw [← sc, empty]; rfl
      simp [zero, cz]
    · simp only [zero, ite_false]
      omega
  refine ⟨out, joined.map Prod.snd, members, cost ▸ exec, cost ▸ steps, ?_, words,
    by simpa only [List.length_map] using joinedLen, partition, ?_⟩
  · simpa only [joinedLen] using outputReg
  · intro addr notHeader srcFrame dstFrame tableFrame outFrame
    apply frame addr notHeader
    · simpa only [sc] using srcFrame
    · simpa only [joinedLen] using dstFrame
    · exact tableFrame
    · simpa only [joinedLen] using outFrame

#print axioms rankedSignatureRuns_length_eq
#print axioms buildSampledDescriptors_steps

end BaselineAudit
