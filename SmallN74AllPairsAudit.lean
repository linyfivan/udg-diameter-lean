module

public import Bfs74LayerLogicAudit
public import View74RowsAudit
import all RealRam
import all BaselineSpec

namespace BaselineAudit
open UDG.Ram

@[expose] public def supBelow {n : ℕ} (f : Fin n → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ (v : ℕ) < j).sup f

@[expose] public def anyBelow {n : ℕ} (p : Fin n → Bool) (j : ℕ) : Bool :=
  decide (∃ v : Fin n, (v : ℕ) < j ∧ p v = true)

public theorem supBelow_zero {n : ℕ} (f : Fin n → ℕ) : supBelow f 0 = 0 := by
  unfold supBelow
  simp

public theorem supBelow_succ {n : ℕ} (f : Fin n → ℕ) {j : ℕ} (hj : j < n) :
    supBelow f (j + 1) = max (supBelow f j) (f ⟨j, hj⟩) := by
  unfold supBelow
  have e : (Finset.univ.filter fun v : Fin n ↦ (v : ℕ) < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter fun v : Fin n ↦ (v : ℕ) < j) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [e, Finset.sup_insert]
  exact max_comm _ _

public theorem le_supBelow {n : ℕ} (f : Fin n → ℕ) {j : ℕ} {v : Fin n} (hv : (v : ℕ) < j) :
    f v ≤ supBelow f j :=
  Finset.le_sup (f := f) (by simp [hv])

public theorem supBelow_le {n : ℕ} {f : Fin n → ℕ} {j B : ℕ}
    (h : ∀ v : Fin n, (v : ℕ) < j → f v ≤ B) : supBelow f j ≤ B :=
  Finset.sup_le fun v hv ↦ h v (by simpa using hv)

public theorem anyBelow_iff {n : ℕ} (p : Fin n → Bool) (j : ℕ) :
    anyBelow p j = true ↔ ∃ v : Fin n, (v : ℕ) < j ∧ p v = true := by
  unfold anyBelow
  simp

public theorem anyBelow_zero {n : ℕ} (p : Fin n → Bool) : anyBelow p 0 = false := by
  unfold anyBelow
  simp

public theorem anyBelow_succ {n : ℕ} (p : Fin n → Bool) {j : ℕ} (hj : j < n) :
    anyBelow p (j + 1) = (anyBelow p j || p ⟨j, hj⟩) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true, anyBelow_iff, anyBelow_iff]
  constructor
  · rintro ⟨v, hv, pv⟩
    by_cases h : (v : ℕ) = j
    · right
      have e : v = ⟨j, hj⟩ := Fin.ext h
      rw [← e]
      exact pv
    · exact Or.inl ⟨v, by omega, pv⟩
  · rintro (⟨v, hv, pv⟩ | pv)
    · exact ⟨v, by omega, pv⟩
    · exact ⟨⟨j, hj⟩, by simp, pv⟩

@[expose] public noncomputable def apDist {n : ℕ} (G : SimpleGraph (Fin n)) (s v : Fin n) : ℕ :=
  seedDist G ({s} : Set (Fin n)) n v

@[expose] public noncomputable def apMax {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ) : ℕ :=
  supBelow (fun s ↦ supBelow (apDist G s) n) i

@[expose] public noncomputable def apFlag {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ) : Bool :=
  anyBelow (fun s ↦ anyBelow (fun v ↦ decide (apDist G s v = n)) n) i

@[expose] public noncomputable def apAnswer {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ∞ :=
  if apFlag G n then ⊤ else (apMax G n : ℕ∞)

public theorem apMax_zero {n : ℕ} (G : SimpleGraph (Fin n)) : apMax G 0 = 0 :=
  supBelow_zero _

public theorem apFlag_zero {n : ℕ} (G : SimpleGraph (Fin n)) : apFlag G 0 = false :=
  anyBelow_zero _

public theorem apMax_succ {n : ℕ} (G : SimpleGraph (Fin n)) {j : ℕ} (hj : j < n) :
    apMax G (j + 1) = max (apMax G j) (supBelow (apDist G ⟨j, hj⟩) n) :=
  supBelow_succ _ hj

public theorem apFlag_succ {n : ℕ} (G : SimpleGraph (Fin n)) {j : ℕ} (hj : j < n) :
    apFlag G (j + 1) =
      (apFlag G j || anyBelow (fun v ↦ decide (apDist G ⟨j, hj⟩ v = n)) n) :=
  anyBelow_succ _ hj

public theorem apDist_le {n : ℕ} (G : SimpleGraph (Fin n)) (s v : Fin n) : apDist G s v ≤ n :=
  seedDist_le _ _ _ v

public theorem apMax_le {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ) : apMax G i ≤ n :=
  supBelow_le fun s _ ↦ supBelow_le fun v _ ↦ apDist_le G s v

public theorem apDist_of_reachable {n : ℕ} {G : SimpleGraph (Fin n)} {s v : Fin n}
    (h : G.Reachable s v) : apDist G s v = G.dist s v :=
  seedDist_singleton_eq_dist_of_le h (by omega)

public theorem dist_lt_of_reachable {n : ℕ} {G : SimpleGraph (Fin n)} {s v : Fin n}
    (h : G.Reachable s v) : G.dist s v < n := by
  obtain ⟨p, path, len⟩ := h.exists_path_of_dist
  have short : p.length < n := by simpa using path.length_lt
  omega

public theorem apDist_of_not_reachable {n : ℕ} {G : SimpleGraph (Fin n)} {s v : Fin n}
    (h : ¬ G.Reachable s v) : apDist G s v = n := by
  unfold apDist
  apply seedDist_eq_of_lt_iInf
  simp only [Set.mem_singleton_iff, iInf_iInf_eq_left]
  rw [SimpleGraph.edist_eq_top_of_not_reachable h]
  exact lt_top_iff_ne_top.mpr (ENat.natCast_ne_top n)

public theorem apDist_eq_iff {n : ℕ} {G : SimpleGraph (Fin n)} {s v : Fin n} :
    apDist G s v = n ↔ ¬ G.Reachable s v := by
  refine ⟨fun e r ↦ ?_, apDist_of_not_reachable⟩
  have h1 := apDist_of_reachable r
  have h2 := dist_lt_of_reachable r
  omega

public theorem apFlag_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    apFlag G n = true ↔ ∃ s v : Fin n, ¬ G.Reachable s v := by
  unfold apFlag
  simp only [anyBelow_iff, decide_eq_true_eq, apDist_eq_iff]
  constructor
  · rintro ⟨s, -, v, -, h⟩
    exact ⟨s, v, h⟩
  · rintro ⟨s, v, h⟩
    exact ⟨s, s.isLt, v, v.isLt, h⟩

public theorem apAnswer_eq_ediam {n : ℕ} (G : SimpleGraph (Fin n)) : apAnswer G = G.ediam := by
  unfold apAnswer
  split_ifs with hf
  · obtain ⟨s, v, h⟩ := (apFlag_iff G).mp hf
    have le := G.edist_le_ediam (u := s) (v := v)
    rw [SimpleGraph.edist_eq_top_of_not_reachable h] at le
    exact (top_le_iff.mp le).symm
  · have reach : ∀ s v : Fin n, G.Reachable s v := by
      intro s v
      by_contra h
      exact hf ((apFlag_iff G).mpr ⟨s, v, h⟩)
    apply le_antisymm
    · by_cases ht : G.ediam = ⊤
      · rw [ht]
        exact le_top
      · obtain ⟨D, hD⟩ := ENat.ne_top_iff_exists.mp ht
        have each : ∀ s v : Fin n, apDist G s v ≤ D := by
          intro s v
          have e := G.edist_le_ediam (u := s) (v := v)
          rw [← (reach s v).coe_dist_eq_edist, ← apDist_of_reachable (reach s v), ← hD] at e
          exact_mod_cast e
        rw [← hD]
        exact_mod_cast (supBelow_le fun s _ ↦ supBelow_le fun v _ ↦ each s v)
    · refine SimpleGraph.ediam_le_iff.mpr fun u v ↦ ?_
      rw [← (reach u v).coe_dist_eq_edist, ← apDist_of_reachable (reach u v)]
      have h1 : apDist G u v ≤ supBelow (apDist G u) n := le_supBelow (apDist G u) v.isLt
      have h2 : supBelow (apDist G u) n ≤ apMax G n :=
        le_supBelow (fun s ↦ supBelow (apDist G s) n) u.isLt
      exact_mod_cast h1.trans h2

public theorem apAnswer_ofInput {n : ℕ} (point : UDG.Spec.Input n) (E Δ : ℕ) :
    apAnswer (Section74Context.ofInput point E Δ).graph = UDG.Spec.exactDiameter point := by
  rw [apAnswer_eq_ediam, Section74Context.ofInput_graph]
  rfl

@[expose] public def apSeedBody : Stmt :=
  .seq (wordOpCell .eq 183 182 177)
  (.seq (storeWordDeref 183 181 0)
  (.seq (addConstCell 181 181 1)
  (.seq (addConstCell 182 182 1) (subConstCell 180 180 1))))

@[expose] public def apScanBody : Stmt :=
  .seq (derefWordCell 181 0 183)
  (.seq (wordOpCell .eq 184 183 dir74N)
  (.seq (wordOpCell .or 179 179 184)
  (.seq (wordOpCell .lt 184 178 183)
  (.seq (iteCell 184 skipStmt (copyWordCell 183 178))
  (.seq (addConstCell 181 181 1) (subConstCell 180 180 1))))))

@[expose] public def apSourceBody (bfs : Stmt) : Stmt :=
  .seq (copyWordCell dir74N 180)
  (.seq (addConstCell 181 (dir74Base .bfsWork) 16)
  (.seq (subCells 182 180 180)
  (.seq (whileCell 180 apSeedBody)
  (.seq (storeWordDeref dir74N (dir74Base .bfsWork) 0)
  (.seq bfs
  (.seq (copyWordCell dir74N 180)
  (.seq (addConstCell 181 (dir74Base .bfsWork) 17)
  (.seq (bumpCell 181 181 dir74N 1)
  (.seq (whileCell 180 apScanBody)
  (.seq (addConstCell 177 177 1) (subConstCell 176 176 1)))))))))))

@[expose] public def allPairsScan74 (bfs : Stmt) : Stmt :=
  .seq (copyWordCell dir74N 176)
  (.seq (subCells 177 176 176)
  (.seq (subCells 178 176 176)
  (.seq (subCells 179 176 176) (whileCell 176 (apSourceBody bfs)))))

@[expose] public def allPairs74 (bfs : Stmt) : Stmt :=
  .seq (allPairsScan74 bfs)
    (iteCell 179 (.seq (loadRankArcControl 1 7 178) (.ret 1)) .retInf)

public theorem apSeedLoop_spec {w n Sd si : ℕ} {m : Mem w}
    (hsi : si < n) (ctl : 256 ≤ Sd) (fit : Sd + n < 2 ^ w)
    (cnt : Holds m 180 n) (ptr : Holds m 181 Sd) (idx : Holds m 182 0) (src : Holds m 177 si) :
    MemSpec (whileCell 180 apSeedBody) m fun k m' ↦
      (∀ v : Fin n, Holds m' (Sd + v) (if (v : ℕ) = si then 1 else 0)) ∧
      FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨ (Sd ≤ a ∧ a < Sd + n)) m m' ∧
      k ≤ 36 * n + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 32)
    (fun i m' ↦ i ≤ n ∧ Holds m' 180 i ∧ Holds m' 181 (Sd + (n - i)) ∧ Holds m' 182 (n - i) ∧
      (∀ v : Fin n, (v : ℕ) < n - i → Holds m' (Sd + v) (if (v : ℕ) = si then 1 else 0)) ∧
      FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨ (Sd ≤ a ∧ a < Sd + n)) m m')
    (by omega) ?_ ?_ (N := n) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, hptr, hidx, done, f⟩
    have r177 : Holds m₁ 177 si := by
      rw [Holds, f.read (i := 177) (by omega) (by omega)]
      exact src
    unfold apSeedBody
    mstep wordOpCell_spec (op := .eq) hidx r177
      (evalWordBinary_eq_ofNat (w := w) (a := n - (i + 1)) (b := si) (by omega) (by omega))
    mstep storeWordDeref_spec (p := Sd + (n - (i + 1))) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, ?_, ?_⟩, by omega⟩
    · intro u hu
      by_cases huv : (u : ℕ) = n - (i + 1)
      · rw [huv]
        simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero]
        rw [bitWord_eq_ofNat_ite]
        simp only [decide_eq_true_eq]
      · have old := done u (by omega)
        simp (disch := omega) only [Holds, cellUpdate_other]
        exact old
    · vr_frame
  · refine ⟨le_rfl, cnt, by rw [Nat.sub_self, Nat.add_zero]; exact ptr,
      by rw [Nat.sub_self]; exact idx, fun v hv ↦ by omega, FrameOn.refl _ _⟩
  · rintro k m' ⟨⟨-, -, -, -, done, f⟩, hk⟩
    exact ⟨fun v ↦ done v (by omega), f, by omega⟩

public theorem apMaxCell_spec {w a b : ℕ} {m : Mem w} (fits : 185 < 2 ^ w)
    (ha : Holds m 178 a) (hb : m (BitVec.ofNat w 183) = some (.word (BitVec.ofNat w b)))
    (hc : m (BitVec.ofNat w 184) = some (.word (bitWord w (decide (a < b))))) :
    MemSpec (iteCell 184 skipStmt (copyWordCell 183 178)) m fun k m' ↦
      m' = cellUpdate m 178 (.word (BitVec.ofNat w (max a b))) ∧ k ≤ 7 := by
  cases h : decide (a < b)
  · rw [h] at hc
    have hab : max a b = a := max_eq_left (by simp at h; omega)
    refine MemSpec.iteCell_zero (by rw [hc]; rfl) (MemSpec.mono (skipStmt_spec m) ?_) (by omega)
    rintro k m' ⟨rfl, rfl⟩
    refine ⟨?_, by omega⟩
    funext x
    unfold cellUpdate
    split_ifs with e
    · rw [e, hab]
      exact ha
    · rfl
  · rw [h] at hc
    have hab : max a b = b := max_eq_right (by simp at h; omega)
    refine MemSpec.iteCell_nonzero hc (one_ne_zero_bitvec (by omega))
      (MemSpec.mono (copyWordCell_spec hb) ?_) (by omega)
    rintro k m' ⟨rfl, rfl⟩
    exact ⟨by rw [hab], by omega⟩

public theorem apScanLoop_spec {w n Dd M : ℕ} {F : Bool} {m : Mem w} {d : Fin n → ℕ}
    (ctl : 256 ≤ Dd) (fit : Dd + n < 2 ^ w) (dle : ∀ v, d v ≤ n) (Mle : M ≤ n)
    (nCell : Holds m dir74N n) (dCells : ∀ v : Fin n, Holds m (Dd + v) (d v))
    (cnt : Holds m 180 n) (ptr : Holds m 181 Dd) (mx : Holds m 178 M)
    (fl : m (BitVec.ofNat w 179) = some (.word (bitWord w F))) :
    MemSpec (whileCell 180 apScanBody) m fun k m' ↦
      Holds m' 178 (max M (supBelow d n)) ∧
      m' (BitVec.ofNat w 179) =
        some (.word (bitWord w (F || anyBelow (fun v ↦ decide (d v = n)) n))) ∧
      FrameOn (fun a ↦ 178 ≤ a ∧ a < 185) m m' ∧ k ≤ 51 * n + 3 := by
  have hN : dir74N = 193 := rfl
  refine MemSpec.mono (MemSpec.countdown_const (c := 47)
    (fun i m' ↦ i ≤ n ∧ Holds m' 180 i ∧ Holds m' 181 (Dd + (n - i)) ∧
      Holds m' 178 (max M (supBelow d (n - i))) ∧
      m' (BitVec.ofNat w 179) =
        some (.word (bitWord w (F || anyBelow (fun v ↦ decide (d v = n)) (n - i)))) ∧
      FrameOn (fun a ↦ 178 ≤ a ∧ a < 185) m m')
    (by omega) ?_ ?_ (N := n) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, hptr, hmx, hfl, f⟩
    have hv : n - (i + 1) < n := by omega
    let v : Fin n := ⟨n - (i + 1), hv⟩
    have dv := dle v
    have rd : Holds m₁ (Dd + (n - (i + 1)) + 0) (d v) := by
      rw [Nat.add_zero, Holds, f.read (i := Dd + (n - (i + 1))) (by omega) (by omega)]
      exact dCells v
    have rn : Holds m₁ dir74N n := by
      rw [Holds, f.read (i := dir74N) (by omega) (by omega)]
      exact nCell
    have oldLe : max M (supBelow d (n - (i + 1))) ≤ n :=
      max_le Mle (supBelow_le fun u _ ↦ dle u)
    unfold apScanBody
    mstep derefWordCell_spec (p := Dd + (n - (i + 1))) hptr rd
    mstep wordOpCell_spec (op := .eq) (by cell_read) (by cell_read)
      (evalWordBinary_eq_ofNat (w := w) (a := d v) (b := n) (by omega) (by omega))
    mstep wordOpCell_spec (op := .or) (by cell_read) (by cell_read)
      (evalWordBinary_or_bitWord w _ _)
    mstep wordOpCell_spec (op := .lt) (by cell_read) (by cell_read)
      (evalWordBinary_lt_ofNat (w := w) (a := max M (supBelow d (n - (i + 1)))) (b := d v)
        (by omega) (by omega))
    refine MemSpec.bind (apMaxCell_spec (a := max M (supBelow d (n - (i + 1)))) (b := d v)
      (by omega) (by vr_read hmx) (by cell_read) (cellUpdate_same _ _ _)) ?_
    rintro k₅ m₅ ⟨rfl, hk₅⟩
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by vr_val, by vr_val, ?_, ?_, ?_⟩, by omega⟩
    · rw [show n - i = n - (i + 1) + 1 by omega, supBelow_succ d hv, ← max_assoc]
      vr_read
    · rw [show n - i = n - (i + 1) + 1 by omega, anyBelow_succ _ hv, Bool.or_assoc]
      cell_read
    · vr_frame
  · refine ⟨le_rfl, cnt, by rw [Nat.sub_self, Nat.add_zero]; exact ptr, ?_, ?_, FrameOn.refl _ _⟩
    · rw [Nat.sub_self, supBelow_zero, max_eq_left (Nat.zero_le M)]
      exact mx
    · rw [Nat.sub_self, anyBelow_zero, Bool.or_false]
      exact fl
  · rintro k m' ⟨⟨-, -, -, hmx, hfl, f⟩, hk⟩
    rw [Nat.sub_zero] at hmx hfl
    exact ⟨hmx, hfl, f, by omega⟩

@[expose] public def ApState
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    {n : ℕ} (ctx : Section74Context n) (m₀ : Mem (wordWidth 96 n)) (r : ℕ)
    (m' : Mem (wordWidth 96 n)) : Prop :=
  r ≤ n ∧ Holds m' 176 r ∧ Holds m' 177 (n - r) ∧ Holds m' 178 (apMax ctx.graph (n - r)) ∧
    m' (BitVec.ofNat _ 179) = some (.word (bitWord _ (apFlag ctx.graph (n - r)))) ∧
    Ready n ctx m' ∧
    FrameOn (fun a ↦ a < 128 ∨ (176 ≤ a ∧ a < 185) ∨ (256 ≤ a ∧ a < seg n) ∨
      (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + seg n)) m₀ m'

public theorem apSourceBody_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {m₀ m₁ : Mem (wordWidth 96 n)} {i : ℕ}
    (dir : Dir74 m₀ n ctx.Δ) (input : InputAt m₀ (regionBase n .input) ctx.point)
    (inv : ApState Ready ctx m₀ (i + 1) m₁) :
    MemSpec (apSourceBody bfs) m₁ fun k m' ↦
      ApState Ready ctx m₀ i m' ∧ k ≤ T n + 87 * n + 60 := by
  obtain ⟨hle, h176, h177, h178, h179, ready₁, f₁⟩ := inv
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have mb := bfs74_mailbox n
  have hN : dir74N = 193 := rfl
  have hdW : dir74Base .bfsWork = 228 := rfl
  have hsi : n - (i + 1) < n := by omega
  have dir₁ : Dir74 m₁ n ctx.Δ := dir.of_same (f₁.same fun a h1 h2 ↦ by
    simp only [low74Dir, cstackBase] at h1 h2; omega) (by unfold cstackBase; omega)
  obtain ⟨dN, -, -, -, dB⟩ := dir₁
  have dW := dB .bfsWork
  unfold apSourceBody
  mstep copyWordCell_spec (by vr_read dN)
  mstep addConstCell_spec (by vr_read dW)
  mstep subCells_spec (by vr_read) (by vr_read)

  refine MemSpec.bind (apSeedLoop_spec (Sd := regionBase n .bfsWork + 16) (si := n - (i + 1))
    hsi (by omega) (by omega) (by vr_val) (by vr_val) (by vr_val) (by vr_read h177)) ?_
  rintro k₄ m₄ ⟨marks, f₄, c₄⟩
  have n4 : m₄ (BitVec.ofNat _ dir74N) = some (.word (BitVec.ofNat _ n)) := by
    rw [f₄.read (i := dir74N) (by omega) (by omega)]
    vr_read dN
  have w4 : m₄ (BitVec.ofNat _ (dir74Base .bfsWork)) =
      some (.word (BitVec.ofNat _ (regionBase n .bfsWork))) := by
    rw [f₄.read (i := dir74Base .bfsWork) (by omega) (by omega)]
    vr_read dW
  mstep storeWordDeref_spec (p := regionBase n .bfsWork) n4 w4

  have fA : FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨
      (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + 16 + n)) m₁
      (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n))) := by
    refine FrameOn.update ?_ (by omega) (by omega)
    refine FrameOn.trans ?_ (f₄.mono fun a h ↦ by omega)
    vr_frame
  have fW5 := f₁.trans (fA.mono fun a h ↦ by omega)
  have dir₅ : Dir74 (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n))) n
      ctx.Δ := dir.of_same (fW5.same fun a h1 h2 ↦ by
        simp only [low74Dir, cstackBase] at h1 h2; omega) (by unfold cstackBase; omega)
  have input₅ := input.of_frame fW5 (by omega) (fun a h1 h2 ↦ by omega)
  have ready₅ := hbfs.ready_frame ctx m₁ _ ready₁
    (fA.same fun a h1 h2 ↦ by simp only [low74Dir, cstackBase] at h1 h2 ⊢; omega)
    (fA.same fun a h1 h2 ↦ by omega) (fA.same fun a h1 h2 ↦ by omega)
    (fA.same fun a h1 h2 ↦ by omega)
  have depth : Holds (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n)))
      (bfsDepth74 n) n := by
    unfold Holds bfsDepth74
    rw [Nat.add_zero, cellUpdate_same]
  let s : Fin n := ⟨n - (i + 1), hsi⟩
  have seedCells : ∀ v : Fin n,
      Holds (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n)))
        (bfsSeed74 n + v) (if v ∈ ({s} : Finset (Fin n)) then 1 else 0) := by
    intro v
    have mv := marks v
    unfold Holds bfsSeed74
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    by_cases hv : (v : ℕ) = n - (i + 1)
    · have mem : v ∈ ({s} : Finset (Fin n)) := by simp [s, Fin.ext_iff, hv]
      have e1 : (if (v : ℕ) = n - (i + 1) then 1 else 0) = 1 := by simp [hv]
      simp only [mem, ↓reduceIte]
      rw [e1] at mv
      exact mv
    · have mem : v ∉ ({s} : Finset (Fin n)) := by simp [s, Fin.ext_iff, hv]
      have e0 : (if (v : ℕ) = n - (i + 1) then 1 else 0) = 0 := by simp [hv]
      simp only [mem, ↓reduceIte]
      rw [e0] at mv
      exact mv
  refine MemSpec.bind (hbfs.spec ctx _ {s} n (by omega) dir₅ input₅ ready₅ depth seedCells) ?_
  rintro c₆ m₆ ⟨dist, ready₆, sLow, sMid, sHigh, cB⟩
  have fBfs := FrameOn.of_bfs sLow sMid sHigh
  have dir₆ : Dir74 m₆ n ctx.Δ := dir₅.of_same
    (sLow.mono (by unfold low74Query low74Dir; omega) le_rfl) (by unfold cstackBase; omega)
  obtain ⟨dN6, -, -, -, dB6⟩ := dir₆
  have dW6 := dB6 .bfsWork
  have keep : ∀ a, 176 ≤ a → a < 180 → m₆ (BitVec.ofNat _ a) = m₁ (BitVec.ofNat _ a) := by
    intro a h1 h2
    rw [sLow.read (by omega) (by unfold low74Query; omega) (by unfold cstackBase; omega),
      fA.read (by omega) (by omega)]
  mstep copyWordCell_spec (by vr_read dN6)
  mstep addConstCell_spec (by vr_read dW6)
  mstep bumpCell_spec (by vr_read) (by vr_read dN6)

  have dCells : ∀ v : Fin n, Holds (cellUpdate (cellUpdate (cellUpdate m₆ 180
      (.word (BitVec.ofNat _ n))) 181 (.word (BitVec.ofNat _ (regionBase n .bfsWork + 17))))
      181 (.word (BitVec.ofNat _ (regionBase n .bfsWork + 17 + 1 * n))))
      (regionBase n .bfsWork + 17 + 1 * n + v) (apDist ctx.graph s v) := by
    intro v
    have dv := dist v
    rw [Finset.coe_singleton] at dv
    simp (disch := omega) only [Holds, cellUpdate_other]
    rw [show regionBase n .bfsWork + 17 + 1 * n + v = bfsDist74 n + v by unfold bfsDist74; omega]
    exact dv
  refine MemSpec.bind (apScanLoop_spec (Dd := regionBase n .bfsWork + 17 + 1 * n)
    (d := apDist ctx.graph s) (M := apMax ctx.graph (n - (i + 1)))
    (F := apFlag ctx.graph (n - (i + 1))) (by omega) (by omega) (fun v ↦ apDist_le _ s v)
    (apMax_le _ _) (by vr_read dN6) dCells (by vr_val) (by vr_read)
    (by vr_read ((keep 178 (by omega) (by omega)).trans h178))
    (by vr_read ((keep 179 (by omega) (by omega)).trans h179))) ?_
  rintro k₁₀ m₁₀ ⟨mx10, fl10, f10, c10⟩
  have r177 : m₁₀ (BitVec.ofNat _ 177) = some (.word (BitVec.ofNat _ (n - (i + 1)))) := by
    rw [f10.read (i := 177) (by omega) (by omega)]
    vr_read ((keep 177 (by omega) (by omega)).trans h177)
  have r176 : m₁₀ (BitVec.ofNat _ 176) = some (.word (BitVec.ofNat _ (i + 1))) := by
    rw [f10.read (i := 176) (by omega) (by omega)]
    vr_read ((keep 176 (by omega) (by omega)).trans h176)
  refine MemSpec.bind (addConstCell_spec r177) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine MemSpec.mono (subConstCell_spec (by vr_read r176)) ?_
  rintro _ m' ⟨rfl, hm'⟩
  have fC : FrameOn (fun a ↦ 176 ≤ a ∧ a < 185) m₆ m' := by
    subst hm'
    refine FrameOn.update (FrameOn.update ?_ (by omega) (by omega)) (by omega) (by omega)
    refine FrameOn.trans ?_ (f10.mono fun a h ↦ by omega)
    vr_frame
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
  · subst hm'
    vr_val
  · subst hm'
    vr_val
  · rw [show n - i = n - (i + 1) + 1 by omega, apMax_succ _ hsi, hm']
    vr_read mx10
  · rw [show n - i = n - (i + 1) + 1 by omega, apFlag_succ _ hsi, hm']
    simp (disch := omega) only [cellUpdate_other]
    exact fl10
  · exact hbfs.ready_frame ctx m₆ _ ready₆
      (fC.same fun a h1 h2 ↦ by simp only [low74Dir, cstackBase] at h1 h2 ⊢; omega)
      (fC.same fun a h1 h2 ↦ by omega) (fC.same fun a h1 h2 ↦ by omega)
      (fC.same fun a h1 h2 ↦ by unfold bfsPrivate74 at h1; omega)
  · exact (f₁.trans (fA.mono fun a h ↦ by omega)).trans
      ((fBfs.mono fun a h ↦ by omega).trans (fC.mono fun a h ↦ by omega))

public theorem allPairsScan74_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {m : Mem (wordWidth 96 n)}
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : Ready n ctx m) :
    MemSpec (allPairsScan74 bfs) m fun k m' ↦
      Holds m' 178 (apMax ctx.graph n) ∧
      m' (BitVec.ofNat _ 179) = some (.word (bitWord _ (apFlag ctx.graph n))) ∧
      Ready n ctx m' ∧
      FrameOn (fun a ↦ a < 128 ∨ (176 ≤ a ∧ a < 185) ∨ (256 ≤ a ∧ a < seg n) ∨
        (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + seg n)) m m' ∧
      k ≤ n * (T n + 87 * n + 64) + 28 := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have hN : dir74N = 193 := rfl
  have dN := dir.1
  unfold allPairsScan74
  mstep copyWordCell_spec dN
  mstep subCells_spec (by vr_read) (by vr_read)
  mstep subCells_spec (by vr_read) (by vr_read)
  mstep subCells_spec (by vr_read) (by vr_read)
  refine MemSpec.mono (MemSpec.countdown_const (c := T n + 87 * n + 60)
    (ApState Ready ctx m) (by omega) ?_ ?_ (N := n) ?_) ?_
  · rintro i m' ⟨hle, h176, -⟩
    exact ⟨by omega, h176⟩
  · intro i m₁ inv
    exact apSourceBody_spec hbfs dir input inv
  · refine ⟨le_rfl, by vr_read, by vr_val, ?_, ?_,
      hbfs.ready_update (hbfs.ready_update (hbfs.ready_update (hbfs.ready_update ready
        (by omega)) (by omega)) (by omega)) (by omega), by vr_frame⟩
    · rw [Nat.sub_self, apMax_zero]
      vr_val
    · rw [Nat.sub_self, apFlag_zero]
      simp (disch := omega) only [cellUpdate_same]
      rfl
  · rintro k m' ⟨⟨-, -, -, h178, h179, ready', f'⟩, hk⟩
    rw [Nat.sub_zero] at h178 h179
    refine ⟨h178, h179, ready', f', ?_⟩
    nlinarith

public theorem allPairs74_returns
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {m : Mem (wordWidth 96 n)}
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : Ready n ctx m) (tape : BitTape) (cursor : ℕ) (σ : Store (wordWidth 96 n))
    (hσ : σ.memory = m) :
    ∃ k, Exec tape (allPairs74 bfs) σ cursor k (.returned (apAnswer ctx.graph)) ∧
      k ≤ n * (T n + 87 * n + 64) + 34 := by
  obtain ⟨k₁, s₁, e₁, mx, fl, -, -, hk⟩ :=
    allPairsScan74_spec hbfs dir input ready tape cursor σ hσ
  have low := low_le_seg n
  have fits := static74_fits n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have amx := apMax_le ctx.graph n
  obtain ⟨s₂, e₂, r0, m₂, -⟩ := loadRankArcControl_exec (σ := s₁) (tape := tape)
    (cursor := cursor) 0 7 (by omega) fl
  unfold allPairs74 iteCell
  cases hf : apFlag ctx.graph n
  · rw [hf] at r0
    have mx₂ : s₂.memory (BitVec.ofNat _ 178) =
        some (.word (BitVec.ofNat _ (apMax ctx.graph n))) := by
      rw [m₂]
      exact mx
    obtain ⟨s₃, e₃, r1, -, -⟩ := loadRankArcControl_exec (σ := s₂) (slot := 178) (tape := tape)
      (cursor := cursor) 1 7 (by omega) mx₂
    have step : machineStep #[Instruction.returnFinite 1] (s₃.at 0) =
        .ret (((BitVec.ofNat (wordWidth 96 n) (apMax ctx.graph n)).toNat : ℕ) : ℕ∞) := by
      simp [machineStep, Store.at, r1]
    have ans : apAnswer ctx.graph =
        (((BitVec.ofNat (wordWidth 96 n) (apMax ctx.graph n)).toNat : ℕ) : ℕ∞) := by
      unfold apAnswer
      rw [hf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rfl
    rw [ans]
    exact ⟨_, Exec.seqNormal e₁ (Exec.seqNormal e₂
      (Exec.iteZeroReturned (by rw [r0]; rfl) (Exec.seqNormal e₃ (Exec.ret step)))), by omega⟩
  · rw [hf] at r0
    have ans : apAnswer ctx.graph = ⊤ := by
      unfold apAnswer
      rw [hf]
      rfl
    rw [ans]
    exact ⟨_, Exec.seqNormal e₁ (Exec.seqNormal e₂
      (Exec.iteNonzero r0 (one_ne_zero_bitvec (by omega)) Exec.retInf)), by omega⟩

public theorem allPairs74_exactDiameter
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} (point : UDG.Spec.Input n) (E Δ : ℕ) {m : Mem (wordWidth 96 n)}
    (dir : Dir74 m n Δ)
    (input : InputAt m (regionBase n .input) (Section74Context.ofInput point E Δ).point)
    (ready : Ready n (Section74Context.ofInput point E Δ) m) (tape : BitTape) (cursor : ℕ)
    (σ : Store (wordWidth 96 n)) (hσ : σ.memory = m) :
    ∃ k, Exec tape (allPairs74 bfs) σ cursor k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ n * (T n + 87 * n + 64) + 34 := by
  rw [← apAnswer_ofInput point E Δ]
  exact allPairs74_returns hbfs (ctx := Section74Context.ofInput point E Δ) dir input ready tape
    cursor σ hσ

#print axioms supBelow_zero
#print axioms supBelow_succ
#print axioms le_supBelow
#print axioms supBelow_le
#print axioms anyBelow_iff
#print axioms anyBelow_zero
#print axioms anyBelow_succ
#print axioms apMax_zero
#print axioms apFlag_zero
#print axioms apMax_succ
#print axioms apFlag_succ
#print axioms apDist_le
#print axioms apMax_le
#print axioms apDist_of_reachable
#print axioms dist_lt_of_reachable
#print axioms apDist_of_not_reachable
#print axioms apDist_eq_iff
#print axioms apFlag_iff
#print axioms apAnswer_eq_ediam
#print axioms apAnswer_ofInput
#print axioms apSeedLoop_spec
#print axioms apMaxCell_spec
#print axioms apScanLoop_spec
#print axioms apSourceBody_spec
#print axioms allPairsScan74_spec
#print axioms allPairs74_returns
#print axioms allPairs74_exactDiameter

end BaselineAudit
