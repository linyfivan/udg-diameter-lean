module

public import Static74Audit

namespace BaselineAudit
open UDG.Ram

macro "pg_keeps" : tactic => `(tactic| (repeat (first
  | exact Keeps.refl _ _ _ _
  | assumption
  | refine Keeps.update ?_ (by omega) (by omega))))

macro "pg_same" : tactic => `(tactic| (repeat (first
  | exact Same.refl _ _ _
  | assumption
  | refine Same.update ?_ (by omega) (by omega))))

section ops
variable {w : ℕ} {m : Mem w}

public theorem piece74LeCells_spec {dst aSlot bSlot a b : ℕ}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b)))
    (aLt : a < 2 ^ w := by omega) (bLt : b < 2 ^ w := by omega)
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (order74OpCells .le dst aSlot bSlot) m
      (Writes 7 (cellUpdate m dst (.word (BitVec.ofNat w (if a ≤ b then 1 else 0))))) := by
  refine order74OpCells_spec aCell bCell ?_ aFits bFits dstFits
  have ule : (BitVec.ofNat w a).ule (BitVec.ofNat w b) = decide (a ≤ b) := by
    simp [BitVec.ule, Nat.mod_eq_of_lt aLt, Nat.mod_eq_of_lt bLt]
  simp only [evalWordBinary, comparisonWord, ule]
  by_cases hab : a ≤ b <;> simp [hab]

end ops

@[expose] public def piece74GroundBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 7) 0 (C + 10))
  (.seq (order74OpCells .add (C + 10) (C + 10) (C + 3))
  (.seq (order74OpCells .le (C + 10) (C + 2) (C + 10))
  (.seq (storeWordDeref (C + 10) (C + 8) 0)
  (.seq (order74OpCells .add (C + 9) (C + 9) (C + 10))
  (.seq (addConstCell (C + 7) (C + 7) 1)
  (.seq (addConstCell (C + 8) (C + 8) 1) (subConstCell (C + 6) (C + 6) 1)))))))

@[expose] public def piece74GroundLoop (C : ℕ) : Stmt := whileCell (C + 6) (piece74GroundBody C)

@[expose] public def piece74Ground (C : ℕ) : Stmt :=
  .seq (copyWordCell dir74N (C + 6))
  (.seq (addConstCell (C + 5) (C + 6) 1)
  (.seq (addConstCell (C + 4) (dir74Base .staticData) 16)
  (.seq (bumpCell (C + 7) (C + 4) (C + 5) 10)
  (.seq (order74OpCells .add (C + 7) (C + 7) C)
  (.seq (derefWordCell (C + 7) 0 (C + 10))
  (.seq (bumpCell (C + 7) (C + 4) (C + 5) 11)
  (.seq (order74OpCells .add (C + 7) (C + 7) C)
  (.seq (derefWordCell (C + 7) 0 (C + 2))
  (.seq (bumpCell (C + 7) (C + 4) (C + 5) 44)
  (.seq (order74OpCells .mul (C + 10) (C + 10) (C + 6))
  (.seq (order74OpCells .add (C + 7) (C + 7) (C + 10))
  (.seq (order74OpCells .add (C + 3) dir74Delta dir74Delta)
  (.seq (copyWordCell (C + 1) (C + 8))
  (.seq (order74OpCells .sub (C + 9) (C + 6) (C + 6)) (piece74GroundLoop C)))))))))))))))

public theorem piece74GroundLoop_spec {w C n row out e D2 : ℕ} {dv : ℕ → ℕ} {m : Mem w}
    (ctrl : C + 11 ≤ row) (below : row + n ≤ out) (fits : out + n < 2 ^ w)
    (eLt : e < 2 ^ w) (dvLt : ∀ t, t < n → dv t + D2 < 2 ^ w)
    (eCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w e)))
    (dCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w D2)))
    (nCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w n)))
    (rowCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w row)))
    (outCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w out)))
    (zeroCell : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w 0)))
    (vals : ∀ t, t < n → m (BitVec.ofNat w (row + t)) = some (.word (BitVec.ofNat w (dv t)))) :
    MemSpec (piece74GroundLoop C) m fun k m' ↦
      (∀ t, t < n → m' (BitVec.ofNat w (out + t)) =
        some (.word (BitVec.ofNat w (if e ≤ dv t + D2 then 1 else 0)))) ∧
      m' (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w
        (∑ t ∈ Finset.range n, if e ≤ dv t + D2 then 1 else 0))) ∧
      Keeps (C + 11) out (out + n) m m' ∧ Same 0 (C + 6) m m' ∧ k ≤ 57 * n + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 53)
    (fun j m' ↦ j ≤ n ∧ m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w j)) ∧
      m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w (row + (n - j)))) ∧
      m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w (out + (n - j)))) ∧
      m' (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w
        (∑ t ∈ Finset.range (n - j), if e ≤ dv t + D2 then 1 else 0))) ∧
      (∀ t, t < n - j → m' (BitVec.ofNat w (out + t)) =
        some (.word (BitVec.ofNat w (if e ≤ dv t + D2 then 1 else 0)))) ∧
      Keeps (C + 11) out (out + (n - j)) m m' ∧ Same 0 (C + 6) m m')
    (by omega) ?_ ?_ (N := n) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro j m₁ ⟨hj, hc, hrow, hout, hcnt, done, f, same⟩
    generalize ht : n - (j + 1) = t at hrow hout hcnt done f
    have e₁ : m₁ (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w e)) :=
      (same.read (by omega) (by omega) (by omega)).trans eCell
    have d₁ : m₁ (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w D2)) :=
      (same.read (by omega) (by omega) (by omega)).trans dCell
    have rd : m₁ (BitVec.ofNat w (row + t + 0)) = some (.word (BitVec.ofNat w (dv t))) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inl (by omega))]
      exact vals t (by omega)
    have lt := dvLt t (by omega)
    unfold piece74GroundBody
    mstep derefWordCell_spec hrow rd
    mstep order74AddCells_spec (by cell_read) (by cell_read)
    mstep piece74LeCells_spec (by cell_read) (by cell_read)
    mstep storeWordDeref_spec (p := out + t) (by cell_read) (by cell_read)
    mstep order74AddCells_spec (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show row + t + 1 = row + (n - j) by omega]
    · cell_read [show out + t + 1 = out + (n - j) by omega]
    · rw [show n - j = t + 1 by omega, Finset.sum_range_succ]
      cell_read
    · intro u hu
      by_cases hut : u = t
      · subst hut; cell_read
      · have := done u (by omega)
        cell_read
    · repeat (first
        | exact f.mono le_rfl le_rfl (by omega)
        | refine Keeps.update ?_ (by omega) (by omega))
    · pg_same
  · refine ⟨le_rfl, nCell, by simpa using rowCell, by simpa using outCell,
      by simpa using zeroCell, fun t ht ↦ by omega, ?_, Same.refl _ _ _⟩
    simpa using Keeps.refl (C + 11) out out m
  · rintro k m' ⟨⟨-, -, -, -, cnt, done, f, same⟩, hk⟩
    simp only [Nat.sub_zero] at cnt done f
    exact ⟨done, cnt, f, same, by omega⟩

public theorem piece74_dist_lt {n : ℕ} {G : SimpleGraph (Fin n)} (conn : G.Connected)
    (u v : Fin n) : G.dist u v < n := by
  obtain ⟨q, hq, hl⟩ := conn.exists_path_of_dist u v
  have := hq.length_lt
  simp only [Fintype.card_fin] at this
  omega

public theorem piece74Ground_spec {w C memBase n : ℕ} {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem w} (h : Static74 m ctx L) (p : Fin L.count)
    (ctrl : C + 11 ≤ low74Dir) (fits : regionBase n .bfsWork ≤ 2 ^ w)
    (hlo : regionBase n .bfsWork ≤ memBase) (outFits : memBase + n < 2 ^ w)
    (hΔ : 2 * ctx.Δ + n < 2 ^ w)
    (pCell : Holds m C p) (outCell : Holds m (C + 1) memBase) :
    MemSpec (piece74Ground C) m fun k m' ↦
      (∀ t : Fin n, Holds m' (memBase + t)
        (if t ∈ relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ
          then 1 else 0)) ∧
      Holds m' (C + 9)
        (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ).card ∧
      Same 0 (C + 2) m m' ∧ Keeps (C + 11) memBase (memBase + n) m m' ∧
      Static74 m' ctx L ∧ k ≤ 57 * n + 165 := by
  obtain ⟨i, hidx, hecc, row⟩ := h.read_relevant p
  obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have ctrl' := ctrl
  unfold low74Dir at ctrl'
  obtain ⟨dN, -, -, dD, dB⟩ := h.dirs.dir
  have dN' : m (BitVec.ofNat w 193) = some (.word (BitVec.ofNat w n)) := dN
  have dD' : m (BitVec.ofNat w 196) = some (.word (BitVec.ofNat w ctx.Δ)) := dD
  have dS' : m (BitVec.ofNat w 227) =
      some (.word (BitVec.ofNat w (regionBase n .staticData))) := dB .staticData
  have iB : (i : ℕ) < L.B := i.isLt
  have pc : (p : ℕ) < L.count := p.isLt
  obtain ⟨cN, bN, -⟩ := h.sizes
  have a10 := static74_cell_lt (stVec_lt (n := n) (k := 10) (by norm_num)
    (show (p : ℕ) ≤ n by omega))
  have a11 := static74_cell_lt (stVec_lt (n := n) (k := 11) (by norm_num)
    (show (p : ℕ) ≤ n by omega))
  have rowEnd : 16 + 44 * (n + 1) + (i : ℕ) * n + n ≤ seg n := by
    have h1 : ((i : ℕ) + 1) * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
    have h2 : ((i : ℕ) + 1) * n = i * n + n := by ring
    have cap := static74Cells_le_seg n
    unfold static74Cells stO stL stD at cap
    omega
  unfold stVec at a10 a11 hidx hecc
  have r10 : m (BitVec.ofNat w (regionBase n .staticData + 16 + 10 * (n + 1) + p)) =
      some (.word (BitVec.ofNat w i)) := by
    rw [show regionBase n .staticData + 16 + 10 * (n + 1) + (p : ℕ) =
      regionBase n .staticData + (16 + 10 * (n + 1)) + p by omega]
    exact hidx
  have r11 : m (BitVec.ofNat w (regionBase n .staticData + 16 + 11 * (n + 1) + p)) =
      some (.word (BitVec.ofNat w (L.eP ctx.graph p))) := by
    rw [show regionBase n .staticData + 16 + 11 * (n + 1) + (p : ℕ) =
      regionBase n .staticData + (16 + 11 * (n + 1)) + p by omega]
    exact hecc
  have conn : ctx.graph.Connected := h.valid.connected
  have dlt : ∀ t : Fin n, ctx.graph.dist (L.rep p) t < n := piece74_dist_lt conn _
  have elt : L.eP ctx.graph p < n := by
    have npos : 0 < n := (L.rep p).pos
    unfold StaticData74.eP StaticData74.ecc
    exact (Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; exact npos)).mpr fun t _ ↦ dlt t
  unfold piece74Ground
  rw [show dir74N = 193 from rfl, show dir74Delta = 196 from rfl,
    show dir74Base .staticData = 227 from rfl]
  mstep copyWordCell_spec (dst := C + 6) dN'
  mstep addConstCell_spec (k := 1) (by cell_read)
  mstep addConstCell_spec (k := 16) (by cell_read)
  mstep bumpCell_spec (mult := 10) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := regionBase n .staticData + 16 + 10 * (n + 1) + p)
    (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 11) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := regionBase n .staticData + 16 + 11 * (n + 1) + p)
    (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 44) (by cell_read) (by cell_read)
  mstep order74MulCells_spec (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep order74OpCells_spec (r := BitVec.ofNat w 0) (by cell_read) (by cell_read)
    (by simp [evalWordBinary])
  refine MemSpec.mono (piece74GroundLoop_spec
    (row := regionBase n .staticData + 16 + 44 * (n + 1) + i * n) (out := memBase)
    (e := L.eP ctx.graph p) (D2 := ctx.Δ + ctx.Δ)
    (dv := fun t ↦ if ht : t < n then ctx.graph.dist (L.rep p) ⟨t, ht⟩ else 0)
    (by omega) (by omega) outFits (by omega) ?_ (by cell_read) (by cell_read) (by cell_read)
    (by cell_read) (by cell_read) (by cell_read) ?_) ?_
  · intro t ht
    have := dlt ⟨t, ht⟩
    simp only [ht, ↓reduceDIte]
    omega
  · intro t ht
    have h₀ := (row ⟨t, ht⟩).1
    have h₁ : m (BitVec.ofNat w (regionBase n .staticData + 16 + 44 * (n + 1) + i * n + t)) =
        some (.word (BitVec.ofNat w (ctx.graph.dist (L.rep p) ⟨t, ht⟩))) := by
      unfold stD at h₀
      rw [show regionBase n .staticData + 16 + 44 * (n + 1) + (i : ℕ) * n + t =
        regionBase n .staticData + (16 + 44 * (n + 1)) + i * n + t by omega]
      exact h₀
    simp only [ht, ↓reduceDIte]
    cell_read
  · rintro k m' ⟨outs, cnt, f, same, hk⟩
    have bit : ∀ t : Fin n,
        (if L.eP ctx.graph p ≤ (fun t ↦ if ht : t < n then ctx.graph.dist (L.rep p) ⟨t, ht⟩
            else 0) (t : ℕ) + (ctx.Δ + ctx.Δ) then 1 else 0) =
          (if t ∈ relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ
            then 1 else 0) := by
      intro t
      simp only [t.isLt, ↓reduceDIte, Fin.eta, mem_relevantFinset_nat]
      split_ifs <;> omega
    have kAll : Keeps (C + 11) memBase (memBase + n) m m' := by
      refine Keeps.trans ?_ f
      pg_keeps
    have sAll : Same 0 (C + 2) m m' := by
      refine Same.trans ?_ (same.mono le_rfl (by omega))
      pg_same
    refine ⟨fun t ↦ ?_, ?_, sAll, kAll, h.of_keeps_above fits kAll ctrl hlo, ?_⟩
    · rw [← bit t]
      exact outs t t.isLt
    · have csum : (∑ t ∈ Finset.range n, if L.eP ctx.graph p ≤
            (fun t ↦ if ht : t < n then ctx.graph.dist (L.rep p) ⟨t, ht⟩ else 0) t +
              (ctx.Δ + ctx.Δ) then 1 else 0) =
          (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ).card := by
        rw [Finset.sum_range, Finset.sum_congr rfl fun t _ ↦ bit t, Finset.sum_boole]
        simp
      rw [← csum]
      exact cnt
    · clear * - hk
      omega

public theorem piece74Ground_pieceRegion {w C n : ℕ} {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem w} (hw : w = wordWidth 96 n) (h : Static74 m ctx L)
    (p : Fin L.count) (ctrl : C + 11 ≤ low74Dir) (hΔ : ctx.Δ ≤ n)
    (pCell : Holds m C p) (outCell : Holds m (C + 1) (regionBase n .piece)) :
    MemSpec (piece74Ground C) m fun k m' ↦
      (∀ t : Fin n, Holds m' (regionBase n .piece + t)
        (if t ∈ relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ
          then 1 else 0)) ∧
      Holds m' (C + 9)
        (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ).card ∧
      Same 0 (C + 2) m m' ∧
      Keeps (C + 11) (regionBase n .piece) (regionBase n .piece + seg n) m m' ∧
      Static74 m' ctx L ∧ k ≤ 57 * n + 165 := by
  have fit := static74_fits n
  have three : 3 * n < seg n := by
    have q := quadratic_le_seg n
    nlinarith
  have pl : regionBase n .bfsWork + seg n ≤ regionBase n .piece :=
    regionBase_le (by simp [Region74.index])
  have outFits : regionBase n .piece + n < 2 ^ wordWidth 96 n :=
    regionBase_add_lt .piece (by omega)
  subst hw
  refine MemSpec.mono (piece74Ground_spec h p ctrl (by omega) (by omega) outFits (by omega)
    pCell outCell) ?_
  rintro k m' ⟨outs, cnt, same, f, st, hk⟩
  exact ⟨outs, cnt, same, f.mono le_rfl le_rfl (by omega), st, hk⟩

#print axioms piece74LeCells_spec
#print axioms piece74GroundLoop_spec
#print axioms piece74_dist_lt
#print axioms piece74Ground_spec
#print axioms piece74Ground_pieceRegion

end BaselineAudit
