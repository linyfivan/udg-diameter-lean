module

public import BeyondImp037SmallTreeAudit
public import BeyondImp037SmallBridgeAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037SmallDriver

open BaselineAudit UDG.Ram Finset BeyondImp037SmallPattern BeyondImp037SmallEval
  BeyondImp037SmallTree BeyondImp037PairRank

@[expose] public def dictSetup37 (E : ℕ) : Stmt :=
  .seq (derefWordCell (E + 1) 0 (E + 6))
  (.seq (copyWordCell (E + 3) (E + 33))
  (.seq (bumpCell (E + 34) (E + 3) (E + 5) 1)
  (.seq (bumpCell (E + 36) (E + 34) (E + 5) 1)
  (.seq (addConstCell (E + 36) (E + 36) 1)
  (.seq (bumpCell (E + 37) (E + 36) (E + 5) 1)
  (.seq (addConstCell (E + 37) (E + 37) 3)
  (.seq (bumpCell (E + 45) (E + 37) (E + 5) 1)
  (.seq (addConstCell (E + 45) (E + 45) 2)
  (.seq (bumpCell (E + 38) (E + 45) (E + 5) 1)
  (.seq (bumpCell (E + 15) (E + 38) (E + 5) 3)
  (.seq (bumpCell (E + 16) (E + 15) (E + 5) 1)
  (.seq (copyWordCell (E + 15) (E + 46))
  (.seq (copyWordCell (E + 16) (E + 47)) (copyWordCell (E + 5) (E + 20)))))))))))))))

@[expose] public def leafArm37 (E : ℕ) : Stmt :=
  .seq (derefWordCell (E + 2) 0 (E + 17))
  (.seq (wordOpCell .mul (E + 7) (E + 17) (E + 9))
  (.seq (bumpCell (E + 7) (E + 10) (E + 7) 1)
  (.seq (copyWordCell (E + 14) (E + 21))
  (.seq (copyWordCell (E + 3) (E + 22))
  (.seq (copyWordCell (E + 34) (E + 23))
  (.seq (copyWordCell (E + 7) (E + 24))
  (.seq (copyWordCell (E + 12) (E + 25))
  (.seq (copyWordCell (E + 13) (E + 26))
  (.seq (copyWordCell (E + 19) (E + 27))
  (.seq (project37_leaf (E + 20) (E + 31)) (storeWordDeref (E + 7) (E + 1) 4)))))))))))

@[expose] public def joinArm37 (E : ℕ) : Stmt :=
  .seq (derefWordCell (E + 2) 2 (E + 17))
  (.seq (wordOpCell .mul (E + 7) (E + 17) (E + 4))
  (.seq (bumpCell (E + 7) (E + 11) (E + 7) 1)
  (.seq (derefWordCell (E + 2) 3 (E + 18))
  (.seq (wordOpCell .mul (E + 8) (E + 18) (E + 4))
  (.seq (bumpCell (E + 8) (E + 11) (E + 8) 1)
  (.seq (copyWordCell (E + 7) (E + 21))
  (.seq (copyWordCell (E + 8) (E + 22))
  (.seq (copyWordCell (E + 3) (E + 23))
  (.seq (copyWordCell (E + 34) (E + 24))
  (.seq (project37_join (E + 20) (E + 31)) (storeWordDeref (E + 16) (E + 1) 4)))))))))))

@[expose] public def dictTail37 (E : ℕ) : Stmt :=
  .seq (storeWordDeref (E + 48) (E + 1) 1)
  (.seq (storeWordDeref (E + 15) (E + 1) 3)
  (.seq (addConstCell (E + 1) (E + 1) 8)
  (.seq (addConstCell (E + 2) (E + 2) 4)
  (.seq (bumpCell (E + 3) (E + 3) (E + 4) 1) (subConstCell E E 1)))))

@[expose] public def dictBody37 (E : ℕ) : Stmt :=
  .seq (dictSetup37 E) (.seq (iteCell (E + 6) (leafArm37 E) (joinArm37 E)) (dictTail37 E))

@[expose] public def dict37Driver (E : ℕ) : Stmt := whileCell E (dictBody37 E)

section Machine

variable {w : ℕ}

public theorem dictSetup37_spec {E RA kd A top : ℕ} {m : Mem w}
    (raC : Holds m (E + 1) RA) (kdC : Holds m RA kd) (aC : Holds m (E + 3) A)
    (tC : Holds m (E + 5) top) (hRA : RA < 2 ^ w) (fE : E + 48 < 2 ^ w) :
    MemSpec (dictSetup37 E) m fun c m' ↦
      Holds m' (E + 6) kd ∧ Holds m' (E + 33) A ∧ Holds m' (E + 34) (A + top) ∧
      Holds m' (E + 36) (A + 2 * top + 1) ∧ Holds m' (E + 37) (A + 3 * top + 4) ∧
      Holds m' (E + 45) (A + 4 * top + 6) ∧ Holds m' (E + 38) (A + 5 * top + 6) ∧
      Holds m' (E + 15) (A + 8 * top + 6) ∧ Holds m' (E + 16) (A + 9 * top + 6) ∧
      Holds m' (E + 46) (A + 8 * top + 6) ∧ Holds m' (E + 47) (A + 9 * top + 6) ∧
      Holds m' (E + 20) top ∧
      FrameOn (fun x ↦ x = E + 6 ∨ x = E + 15 ∨ x = E + 16 ∨ x = E + 20 ∨ x = E + 33 ∨
        x = E + 34 ∨ (E + 36 ≤ x ∧ x < E + 39) ∨ (E + 45 ≤ x ∧ x < E + 48)) m m' ∧
      c = 99 := by
  unfold dictSetup37
  mstep derefWordCell_spec (p := RA) (off := 0) (v := BitVec.ofNat w kd) raC
    (by simpa using kdC)
  mstep copyWordCell_spec (v := BitVec.ofNat w A) (by vr_read aC)
  mstep bumpCell_spec (mult := 1) (a := A) (b := top) (by vr_read aC) (by vr_read tC)
  mstep bumpCell_spec (mult := 1) (a := A + 1 * top) (b := top) (by vr_read) (by vr_read tC)
  mstep addConstCell_spec (a := A + 1 * top + 1 * top) (k := 1) (by vr_read)
  mstep bumpCell_spec (mult := 1) (a := A + 1 * top + 1 * top + 1) (b := top) (by vr_read)
    (by vr_read tC)
  mstep addConstCell_spec (a := A + 1 * top + 1 * top + 1 + 1 * top) (k := 3) (by vr_read)
  mstep bumpCell_spec (mult := 1) (a := A + 1 * top + 1 * top + 1 + 1 * top + 3) (b := top)
    (by vr_read) (by vr_read tC)
  mstep addConstCell_spec (a := A + 1 * top + 1 * top + 1 + 1 * top + 3 + 1 * top) (k := 2)
    (by vr_read)
  mstep bumpCell_spec (mult := 1) (a := A + 1 * top + 1 * top + 1 + 1 * top + 3 + 1 * top + 2)
    (b := top) (by vr_read) (by vr_read tC)
  mstep bumpCell_spec (mult := 3)
    (a := A + 1 * top + 1 * top + 1 + 1 * top + 3 + 1 * top + 2 + 1 * top) (b := top)
    (by vr_read) (by vr_read tC)
  mstep bumpCell_spec (mult := 1)
    (a := A + 1 * top + 1 * top + 1 + 1 * top + 3 + 1 * top + 2 + 1 * top + 3 * top) (b := top)
    (by vr_read) (by vr_read tC)
  mstep copyWordCell_spec
    (v := BitVec.ofNat w (A + 1 * top + 1 * top + 1 + 1 * top + 3 + 1 * top + 2 + 1 * top +
      3 * top)) (by vr_read)
  mstep copyWordCell_spec
    (v := BitVec.ofNat w (A + 1 * top + 1 * top + 1 + 1 * top + 3 + 1 * top + 2 + 1 * top +
      3 * top + 1 * top)) (by vr_read)
  mlast copyWordCell_spec (v := BitVec.ofNat w top) (by vr_read tC)
  refine ⟨by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val,
    by vr_val, by vr_val, by vr_val, by vr_val, by vr_frame, rfl⟩

public theorem leafArm37_spec {n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n)) (Δ : ℕ)
    (i0 i : Fin L.B) {rep : ℕ → Fin n} {E RA TA A top U R RP DB R0 : ℕ} {m : Mem w}
    (blk : PrBlock37 m (E + 31) top U R A (A + top) (A + 2 * top + 1) (A + 3 * top + 4)
      (A + 4 * top + 6) (A + 5 * top + 6) (A + 8 * top + 6) (A + 9 * top + 6))
    (lay : PrLay37 w (E + 31) top U R A (A + top) (A + 2 * top + 1) (A + 3 * top + 4)
      (A + 4 * top + 6) (A + 5 * top + 6) (A + 8 * top + 6) (A + 9 * top + 6))
    (hRP1 : E + 67 ≤ RP) (hRP2 : RP + top ≤ A) (hDB1 : E + 67 ≤ DB + i * n)
    (hDB2 : DB + i * n + n ≤ A) (hR01 : E + 67 ≤ R0) (hR02 : R0 + n ≤ A) (hTA : TA < 2 ^ w)
    (hRA1 : E + 67 ≤ RA) (hRA2 : RA + 8 ≤ A)
    (zle : ∀ t, t < top → G.dist (L.bdAt i0) (rep t) ≤ G.dist (L.bdAt i) (rep t) + 2 * Δ)
    (r0Lt : ∀ t, t < top → G.dist (L.bdAt i0) (rep t) < 2 ^ w)
    (zU : ∀ t, t < top → L.classKey G Δ i0 i (rep t) < U)
    (raC : Holds m (E + 1) RA) (taC : Holds m (E + 2) TA) (aC : Holds m (E + 3) A)
    (nC : Holds m (E + 9) n) (dbC : Holds m (E + 10) DB) (r0c : Holds m (E + 12) R0)
    (d2C : Holds m (E + 13) (2 * Δ)) (rpc : Holds m (E + 14) RP) (zC : Holds m (E + 19) 0)
    (tC : Holds m (E + 20) top) (bC : Holds m (E + 34) (A + top)) (loC : Holds m TA i)
    (rpC : ∀ t, t < top → Holds m (RP + t) (rep t : ℕ))
    (riC : ∀ x : Fin n, Holds m (DB + i * n + x) (G.dist (L.bdAt i) x))
    (r0C : ∀ x : Fin n, Holds m (R0 + x) (G.dist (L.bdAt i0) x)) :
    MemSpec (leafArm37 E) m fun c m' ↦
      ∃ q : ℕ, ∃ lab : ℕ → ℕ,
        IsDict37 top q (fun t ↦ projKey L G Δ i0 {i} (rep t)) lab ∧
        (∀ t, t < top → Holds m' (A + 4 * top + 6 + t) (lab t)) ∧ Holds m' (E + 48) q ∧
        (∀ t, t < top → Holds m' (A + 8 * top + 6 + lab t) (L.classKey G Δ i0 i (rep t))) ∧
        Holds m' (RA + 4) (DB + i * n) ∧
        FrameOn (fun x ↦ x = E + 7 ∨ x = E + 17 ∨ (E + 20 ≤ x ∧ x < E + 31) ∨
          (E + 39 ≤ x ∧ x < E + 67) ∨ (A ≤ x ∧ x < A + 10 * top + 6) ∨ x = RA + 4) m m' ∧
        c ≤ (20 * top + 23) * R + 434 * top + 208 := by
  have := lay.kPos; have := lay.fits
  unfold leafArm37
  mstep derefWordCell_spec (p := TA) (off := 0) (v := BitVec.ofNat w i) taC (by simpa using loC)
  mstep wordOpCell_spec (va := BitVec.ofNat w i) (vb := BitVec.ofNat w n) (by vr_read)
    (by vr_read nC) (eval_mul37 i n)
  mstep bumpCell_spec (mult := 1) (a := DB) (b := i * n) (by vr_read dbC) (by vr_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w RP) (by vr_read rpc)
  mstep copyWordCell_spec (v := BitVec.ofNat w A) (by vr_read aC)
  mstep copyWordCell_spec (v := BitVec.ofNat w (A + top)) (by vr_read bC)
  mstep copyWordCell_spec (v := BitVec.ofNat w (DB + 1 * (i * n))) (by vr_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w R0) (by vr_read r0c)
  mstep copyWordCell_spec (v := BitVec.ofNat w (2 * Δ)) (by vr_read d2C)
  mstep copyWordCell_spec (v := BitVec.ofNat w 0) (by vr_read zC)
  refine MemSpec.bind (project37_leaf_spec L G Δ i0 i (rep := rep) (E := E + 20) (C := E + 31)
    (RP := RP) (RI := DB + i * n) (R0 := R0)
    (blk.of_frame (W := fun x ↦ x = E + 7 ∨ x = E + 17 ∨ (E + 21 ≤ x ∧ x < E + 28)) lay
      (by vr_frame) (fun x h1 h2 ↦ by omega))
    lay (by omega) (by omega) hRP2 (by omega) hDB2 (by omega) hR02 zle r0Lt zU
    (by vr_read tC) (by vr_read) (by vr_read) (by vr_read) (by vr_val) (by vr_read) (by vr_read)
    (by vr_read) (fun t ht ↦ by vr_read (rpC t ht)) (fun x ↦ by vr_read (riC x))
    (fun x ↦ by vr_read (r0C x))) ?_
  rintro c₁ m₁ ⟨q, lab, d, hJ, hq, hinv, f₁, hc₁⟩
  have qle : ∀ t, t < top → lab t < top := fun t ht ↦ by
    have := d.2.1 t ht
    have : q ≤ top := by
      have h1 : range q ⊆ (range top).image lab := fun j hj ↦ by
        obtain ⟨t', ht', e⟩ := d.2.2 j (mem_range.mp hj)
        exact mem_image.mpr ⟨t', mem_range.mpr ht', e⟩
      have := card_le_card h1
      rw [card_range] at this
      exact this.trans (card_image_le.trans (card_range top).le)
    omega
  have rd : ∀ x, x < 2 ^ w → (x < E + 20 ∨ (E + 31 ≤ x ∧ x < E + 39) ∨ (E + 67 ≤ x ∧ x < A)) →
      m₁ (BitVec.ofNat w x) = _ := fun x hx h ↦ f₁.read hx (by omega)
  have ri : Holds m₁ (E + 7) (DB + 1 * (i * n)) := by rw [Holds, rd _ (by omega) (by omega)]; vr_read
  have ra : Holds m₁ (E + 1) RA := by rw [Holds, rd _ (by omega) (by omega)]; vr_read raC
  mlast storeWordDeref_spec (p := RA) (off := 4) (v := BitVec.ofNat w (DB + 1 * (i * n))) ri ra
  refine ⟨q, lab, d, fun t ht ↦ by vr_read (hJ t ht), by vr_read hq,
    fun t ht ↦ by have := qle t ht; vr_read ((hinv t ht).1), by vr_val, ?_, by omega⟩
  refine FrameOn.trans (W := fun x ↦ x = E + 7 ∨ x = E + 17 ∨ (E + 20 ≤ x ∧ x < E + 31) ∨
    (E + 39 ≤ x ∧ x < E + 67) ∨ (A ≤ x ∧ x < A + 10 * top + 6) ∨ x = RA + 4)
    (FrameOn.trans (FrameOn.mono (W := fun x ↦ x = E + 7 ∨ x = E + 17 ∨ (E + 21 ≤ x ∧ x < E + 28))
      (by vr_frame) fun x hx ↦ by omega) (f₁.mono fun x hx ↦ by omega)) (by vr_frame)

public theorem joinArm37_spec {n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n)) (Δ : ℕ)
    (i0 : Fin L.B) {A₁ A₂ : Finset (Fin L.B)} {rep : ℕ → Fin n} {q₁ q₂ : ℕ}
    {lab₁ lab₂ : ℕ → ℕ} {E RA TA A top U R WS WJ c₁ c₂ : ℕ} {m : Mem w}
    (d₁ : IsDict37 top q₁ (fun t ↦ projKey L G Δ i0 A₁ (rep t)) lab₁)
    (d₂ : IsDict37 top q₂ (fun t ↦ projKey L G Δ i0 A₂ (rep t)) lab₂)
    (hq₁ : q₁ ≤ U) (hq₂ : q₂ ≤ U)
    (blk : PrBlock37 m (E + 31) top U R A (A + top) (A + 2 * top + 1) (A + 3 * top + 4)
      (A + 4 * top + 6) (A + 5 * top + 6) (A + 8 * top + 6) (A + 9 * top + 6))
    (lay : PrLay37 w (E + 31) top U R A (A + top) (A + 2 * top + 1) (A + 3 * top + 4)
      (A + 4 * top + 6) (A + 5 * top + 6) (A + 8 * top + 6) (A + 9 * top + 6))
    (hJ1 : E + 67 ≤ WJ + c₁ * WS) (hJ1' : WJ + c₁ * WS + top ≤ A)
    (hJ2 : E + 67 ≤ WJ + c₂ * WS) (hJ2' : WJ + c₂ * WS + top ≤ A)
    (hTA0 : E + 67 ≤ TA) (hTA : TA + 4 < 2 ^ w) (hRA1 : E + 67 ≤ RA) (hRA2 : RA + 8 ≤ A)
    (raC : Holds m (E + 1) RA) (taC : Holds m (E + 2) TA) (aC : Holds m (E + 3) A)
    (wsC : Holds m (E + 4) WS) (wjC : Holds m (E + 11) WJ)
    (rbC : Holds m (E + 16) (A + 9 * top + 6)) (tC : Holds m (E + 20) top)
    (bC : Holds m (E + 34) (A + top)) (c1C : Holds m (TA + 2) c₁) (c2C : Holds m (TA + 3) c₂)
    (l1C : ∀ t, t < top → Holds m (WJ + c₁ * WS + t) (lab₁ t))
    (l2C : ∀ t, t < top → Holds m (WJ + c₂ * WS + t) (lab₂ t)) :
    MemSpec (joinArm37 E) m fun c m' ↦
      ∃ q : ℕ, ∃ lab : ℕ → ℕ,
        IsDict37 top q (fun t ↦ projKey L G Δ i0 (A₁ ∪ A₂) (rep t)) lab ∧
        (∀ t, t < top → Holds m' (A + 4 * top + 6 + t) (lab t)) ∧ Holds m' (E + 48) q ∧
        (∀ t, t < top → Holds m' (A + 8 * top + 6 + lab t) (lab₁ t) ∧
          Holds m' (A + 9 * top + 6 + lab t) (lab₂ t)) ∧
        Holds m' (RA + 4) (A + 9 * top + 6) ∧
        FrameOn (fun x ↦ x = E + 7 ∨ x = E + 8 ∨ x = E + 17 ∨ x = E + 18 ∨
          (E + 20 ≤ x ∧ x < E + 31) ∨ (E + 39 ≤ x ∧ x < E + 67) ∨
          (A ≤ x ∧ x < A + 10 * top + 6) ∨ x = RA + 4) m m' ∧
        c ≤ (20 * top + 23) * R + 402 * top + 218 := by
  have := lay.kPos; have := lay.fits
  unfold joinArm37
  mstep derefWordCell_spec (p := TA) (off := 2) (v := BitVec.ofNat w c₁) taC c1C
  mstep wordOpCell_spec (va := BitVec.ofNat w c₁) (vb := BitVec.ofNat w WS) (by vr_read)
    (by vr_read wsC) (eval_mul37 c₁ WS)
  mstep bumpCell_spec (mult := 1) (a := WJ) (b := c₁ * WS) (by vr_read wjC) (by vr_read)
  mstep derefWordCell_spec (p := TA) (off := 3) (v := BitVec.ofNat w c₂) (by vr_read taC)
    (by vr_read c2C)
  mstep wordOpCell_spec (va := BitVec.ofNat w c₂) (vb := BitVec.ofNat w WS) (by vr_read)
    (by vr_read wsC) (eval_mul37 c₂ WS)
  mstep bumpCell_spec (mult := 1) (a := WJ) (b := c₂ * WS) (by vr_read wjC) (by vr_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w (WJ + 1 * (c₁ * WS))) (by vr_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w (WJ + 1 * (c₂ * WS))) (by vr_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w A) (by vr_read aC)
  mstep copyWordCell_spec (v := BitVec.ofNat w (A + top)) (by vr_read bC)
  refine MemSpec.bind (project37_join_spec L G Δ i0 (rep := rep) (E := E + 20) (C := E + 31)
    (J1 := WJ + c₁ * WS) (J2 := WJ + c₂ * WS) d₁ d₂ hq₁ hq₂
    (blk.of_frame (W := fun x ↦ x = E + 7 ∨ x = E + 8 ∨ x = E + 17 ∨ x = E + 18 ∨
      (E + 21 ≤ x ∧ x < E + 25)) lay (by vr_frame) (fun x h1 h2 ↦ by omega))
    lay (by omega) (by omega) hJ1' (by omega) hJ2'
    (by vr_read tC) (by vr_val) (by vr_val) (by vr_read) (by vr_read)
    (fun t ht ↦ by vr_read (l1C t ht)) (fun t ht ↦ by vr_read (l2C t ht))) ?_
  rintro c₁' m₁ ⟨q, lab, d, hJ, hq, hinv, f₁, hc₁⟩
  have qle : ∀ t, t < top → lab t < top := fun t ht ↦ by
    have := d.2.1 t ht
    have : q ≤ top := by
      have h1 : range q ⊆ (range top).image lab := fun j hj ↦ by
        obtain ⟨t', ht', e⟩ := d.2.2 j (mem_range.mp hj)
        exact mem_image.mpr ⟨t', mem_range.mpr ht', e⟩
      have := card_le_card h1
      rw [card_range] at this
      exact this.trans (card_image_le.trans (card_range top).le)
    omega
  have rd : ∀ x, x < 2 ^ w → (x < E + 20 ∨ (E + 31 ≤ x ∧ x < E + 39) ∨ (E + 67 ≤ x ∧ x < A)) →
      m₁ (BitVec.ofNat w x) = _ := fun x hx h ↦ f₁.read hx (by omega)
  have rb : Holds m₁ (E + 16) (A + 9 * top + 6) := by
    rw [Holds, rd _ (by omega) (by omega)]; vr_read rbC
  have ra : Holds m₁ (E + 1) RA := by rw [Holds, rd _ (by omega) (by omega)]; vr_read raC
  mlast storeWordDeref_spec (p := RA) (off := 4) (v := BitVec.ofNat w (A + 9 * top + 6)) rb ra
  refine ⟨q, lab, d, fun t ht ↦ by vr_read (hJ t ht), by vr_read hq,
    fun t ht ↦ by have := qle t ht; exact ⟨by vr_read ((hinv t ht).1), by vr_read ((hinv t ht).2)⟩,
    by vr_val, ?_, by omega⟩
  refine FrameOn.trans (W := fun x ↦ x = E + 7 ∨ x = E + 8 ∨ x = E + 17 ∨ x = E + 18 ∨
    (E + 20 ≤ x ∧ x < E + 31) ∨ (E + 39 ≤ x ∧ x < E + 67) ∨
    (A ≤ x ∧ x < A + 10 * top + 6) ∨ x = RA + 4)
    (FrameOn.trans (FrameOn.mono (W := fun x ↦ x = E + 7 ∨ x = E + 8 ∨ x = E + 17 ∨
      x = E + 18 ∨ (E + 21 ≤ x ∧ x < E + 25)) (by vr_frame) fun x hx ↦ by omega)
      (f₁.mono fun x hx ↦ by omega)) (by vr_frame)

public theorem dictTail37_spec {E i RA TA A WS q Lb : ℕ} {m : Mem w}
    (cntC : Holds m E (i + 1)) (raC : Holds m (E + 1) RA) (taC : Holds m (E + 2) TA)
    (aC : Holds m (E + 3) A) (wsC : Holds m (E + 4) WS) (lbC : Holds m (E + 15) Lb)
    (qC : Holds m (E + 48) q) (hRA : E + 49 ≤ RA) (fRA : RA + 8 < 2 ^ w) :
    MemSpec (dictTail37 E) m fun c m' ↦
      Holds m' E i ∧ Holds m' (E + 1) (RA + 8) ∧ Holds m' (E + 2) (TA + 4) ∧
      Holds m' (E + 3) (A + WS) ∧ Holds m' (RA + 1) q ∧ Holds m' (RA + 3) Lb ∧
      FrameOn (fun x ↦ (E ≤ x ∧ x < E + 4) ∨ x = RA + 1 ∨ x = RA + 3) m m' ∧ c = 40 := by
  unfold dictTail37
  mstep storeWordDeref_spec (p := RA) (off := 1) (v := BitVec.ofNat w q) qC raC
  mstep storeWordDeref_spec (p := RA) (off := 3) (v := BitVec.ofNat w Lb) (by vr_read lbC)
    (by vr_read raC)
  mstep addConstCell_spec (a := RA) (k := 8) (by vr_read raC)
  mstep addConstCell_spec (a := TA) (k := 4) (by vr_read taC)
  mstep bumpCell_spec (mult := 1) (a := A) (b := WS) (by vr_read aC) (by vr_read wsC)
  mlast subConstCell_spec (a := i + 1) (k := 1) (by vr_read cntC)
  refine ⟨by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_frame, rfl⟩

end Machine

@[expose] public def blk37 (B lo hi v : ℕ) : Finset (Fin B) :=
  ivl B (t37Blk lo hi v).1 (t37Blk lo hi v).2

@[expose] public def row37 {B : ℕ} (i0 : Fin B) (lo hi v : ℕ) : Fin B :=
  if h : (t37Blk lo hi v).1 < B then ⟨(t37Blk lo hi v).1, h⟩ else i0

@[expose] public def fb37 (n : ℕ) {B : ℕ} (i0 : Fin B) (lo hi DB WB WS top v : ℕ) : ℕ :=
  if t37IsLf lo hi v then DB + (row37 i0 lo hi v : ℕ) * n else WB + v * WS + 9 * top + 6

@[expose] public def drvW37 (E WB WS NR N x : ℕ) : Prop :=
  (E ≤ x ∧ x < E + 4) ∨ (E + 6 ≤ x ∧ x < E + 9) ∨ (E + 15 ≤ x ∧ x < E + 19) ∨
    (E + 20 ≤ x ∧ x < E + 31) ∨ (E + 33 ≤ x ∧ x < E + 35) ∨ (E + 36 ≤ x ∧ x < E + 67) ∨
    (WB ≤ x ∧ x < WB + N * WS) ∨
    (NR ≤ x ∧ x < NR + 8 * N ∧ ((x - NR) % 8 = 1 ∨ (x - NR) % 8 = 3 ∨ (x - NR) % 8 = 4))

section Loop

variable {w n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n)) (Δ : ℕ) (i0 : Fin L.B)

public structure DNode37 (m : Mem w) (lo hi top : ℕ) (rep : ℕ → Fin n) (WB WS NR DB : ℕ)
    (q : ℕ → ℕ) (lab lv rv : ℕ → ℕ → ℕ) (u : ℕ) : Prop where
  dict : IsDict37 top (q u) (fun t ↦ projKey L G Δ i0 (blk37 L.B lo hi u) (rep t)) (lab u)
  qle : q u ≤ top
  labC : ∀ t, t < top → Holds m (WB + u * WS + 4 * top + 6 + t) (lab u t)
  lvC : ∀ j, j < q u → Holds m (WB + u * WS + 8 * top + 6 + j) (lv u j)
  rvC : t37IsLf lo hi u = false → ∀ j, j < q u → Holds m (WB + u * WS + 9 * top + 6 + j) (rv u j)
  leafInv : t37IsLf lo hi u = true → ∀ t, t < top →
    lv u (lab u t) = L.classKey G Δ i0 (row37 i0 lo hi u) (rep t)
  lfInv : t37IsLf lo hi u = false → ∀ t, t < top → lv u (lab u t) = lab (t37C1 lo hi u) t
  rgInv : t37IsLf lo hi u = false → ∀ t, t < top → rv u (lab u t) = lab (t37C2 lo hi u) t
  qC : Holds m (NR + 8 * u + 1) (q u)
  faC : Holds m (NR + 8 * u + 3) (WB + u * WS + 8 * top + 6)
  fbC : Holds m (NR + 8 * u + 4) (fb37 n i0 lo hi DB WB WS top u)

public theorem DNode37.of_frame {m m' : Mem w} {lo hi top : ℕ} {rep : ℕ → Fin n}
    {WB WS NR DB : ℕ} {q : ℕ → ℕ} {lab lv rv : ℕ → ℕ → ℕ} {u : ℕ} {W : ℕ → Prop}
    (d : DNode37 L G Δ i0 m lo hi top rep WB WS NR DB q lab lv rv u) (f : FrameOn W m m')
    (fits : WB + u * WS + 10 * top + 6 < 2 ^ w) (fitsR : NR + 8 * u + 8 < 2 ^ w)
    (hW : ∀ x, ((WB + u * WS ≤ x ∧ x < WB + u * WS + 10 * top + 6) ∨ x = NR + 8 * u + 1 ∨
      x = NR + 8 * u + 3 ∨ x = NR + 8 * u + 4) → ¬ W x) :
    DNode37 L G Δ i0 m' lo hi top rep WB WS NR DB q lab lv rv u := by
  have ql := d.qle
  refine ⟨d.dict, d.qle, fun t ht ↦ (d.labC t ht).frameOn f (by omega) (hW _ (by omega)),
    fun j hj ↦ (d.lvC j hj).frameOn f (by omega) (hW _ (by omega)),
    fun hb j hj ↦ (d.rvC hb j hj).frameOn f (by omega) (hW _ (by omega)), d.leafInv, d.lfInv,
    d.rgInv, d.qC.frameOn f (by omega) (hW _ (by omega)),
    d.faC.frameOn f (by omega) (hW _ (by omega)), d.fbC.frameOn f (by omega) (hW _ (by omega))⟩

public theorem DNode37.update {m : Mem w} {lo hi top : ℕ} {rep : ℕ → Fin n}
    {WB WS NR DB : ℕ} {q : ℕ → ℕ} {lab lv rv : ℕ → ℕ → ℕ} {u v : ℕ}
    (d : DNode37 L G Δ i0 m lo hi top rep WB WS NR DB q lab lv rv u) (huv : u ≠ v)
    (hc : t37IsLf lo hi u = false → t37C1 lo hi u ≠ v ∧ t37C2 lo hi u ≠ v)
    (qv : ℕ) (labv lvv rvv : ℕ → ℕ) :
    DNode37 L G Δ i0 m lo hi top rep WB WS NR DB (fun x ↦ if x = v then qv else q x)
      (fun x ↦ if x = v then labv else lab x) (fun x ↦ if x = v then lvv else lv x)
      (fun x ↦ if x = v then rvv else rv x) u := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩ := d
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, d10, d11⟩ <;> simp only [huv, ↓reduceIte]
  · exact d1
  · exact d2
  · exact d3
  · exact d4
  · exact d5
  · exact d6
  · intro hb t ht
    simp only [(hc hb).1, ↓reduceIte]
    exact d7 hb t ht
  · intro hb t ht
    simp only [(hc hb).2, ↓reduceIte]
    exact d8 hb t ht
  · exact d9

public structure DArm37 (m : Mem w) (lo hi top : ℕ) (rep : ℕ → Fin n) (E WB WS NR DB : ℕ)
    (lab : ℕ → ℕ → ℕ) (v qv : ℕ) (labv lvv rvv : ℕ → ℕ) : Prop where
  dict : IsDict37 top qv (fun t ↦ projKey L G Δ i0 (blk37 L.B lo hi v) (rep t)) labv
  qle : qv ≤ top
  labC : ∀ t, t < top → Holds m (WB + v * WS + 4 * top + 6 + t) (labv t)
  qC : Holds m (E + 48) qv
  lvC : ∀ j, j < qv → Holds m (WB + v * WS + 8 * top + 6 + j) (lvv j)
  rvC : t37IsLf lo hi v = false → ∀ j, j < qv → Holds m (WB + v * WS + 9 * top + 6 + j) (rvv j)
  leafInv : t37IsLf lo hi v = true → ∀ t, t < top →
    lvv (labv t) = L.classKey G Δ i0 (row37 i0 lo hi v) (rep t)
  lfInv : t37IsLf lo hi v = false → ∀ t, t < top → lvv (labv t) = lab (t37C1 lo hi v) t
  rgInv : t37IsLf lo hi v = false → ∀ t, t < top → rvv (labv t) = lab (t37C2 lo hi v) t
  fbC : Holds m (NR + 8 * v + 4) (fb37 n i0 lo hi DB WB WS top v)

public structure DrvEnv37 (m : Mem w) (E lo hi top U R WS WB NR TR VB S DB R0 RP : ℕ)
    (rep : ℕ → Fin n) : Prop where
  wsC : Holds m (E + 4) WS
  topC : Holds m (E + 5) top
  nC : Holds m (E + 9) n
  dbC : Holds m (E + 10) DB
  wjC : Holds m (E + 11) (WB + 4 * top + 6)
  r0c : Holds m (E + 12) R0
  d2C : Holds m (E + 13) (2 * Δ)
  rpc : Holds m (E + 14) RP
  zC : Holds m (E + 19) 0
  kC : Holds m (E + 31) top
  uC : Holds m (E + 32) U
  rC : Holds m (E + 35) R
  recs : ∀ v, v < t37N lo hi → T37Rec m TR NR VB S lo hi v
  rpC : ∀ t, t < top → Holds m (RP + t) (rep t : ℕ)
  dC : ∀ (i : Fin L.B) (x : Fin n), Holds m (DB + i * n + x) (G.dist (L.bdAt i) x)
  r0C : ∀ x : Fin n, Holds m (R0 + x) (G.dist (L.bdAt i0) x)

end Loop

public structure DrvLay37 (w E N top U R WS WB NR TR DB R0 RP n B : ℕ) : Prop where
  rp1 : E + 67 ≤ RP
  rp2 : RP + top ≤ NR
  db1 : E + 67 ≤ DB
  db2 : DB + B * n ≤ NR
  r01 : E + 67 ≤ R0
  r02 : R0 + n ≤ NR
  tr1 : E + 67 ≤ TR
  tr2 : TR + 4 * N ≤ NR
  nr : NR + 8 * N ≤ WB
  win : 10 * top + 6 ≤ WS
  fits : WB + N * WS < 2 ^ w
  kPos : 0 < top
  topU : top ≤ U
  digits : R ≤ w
  room : U * U * top ≤ 2 ^ R

public theorem stride37_le {WB WS u v : ℕ} (h : u < v) : WB + u * WS + WS ≤ WB + v * WS := by
  have := Nat.mul_le_mul_right WS (show u + 1 ≤ v by omega)
  rw [add_mul, one_mul] at this
  omega

public theorem IsDict37.q_le {α : Type*} {top q : ℕ} {key : ℕ → α} {lab : ℕ → ℕ}
    (d : IsDict37 top q key lab) : q ≤ top := by
  have h1 : range q ⊆ (range top).image lab := fun j hj ↦ by
    obtain ⟨t', ht', e⟩ := d.2.2 j (mem_range.mp hj)
    exact mem_image.mpr ⟨t', mem_range.mpr ht', e⟩
  have := card_le_card h1
  rw [card_range] at this
  exact this.trans (card_image_le.trans (card_range top).le)

section Arm

variable {w n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n)) (Δ : ℕ) (i0 : Fin L.B)

public theorem row37_val {lo hi v : ℕ} (hlo : lo < hi) (hB : hi ≤ L.B) (hv : v < t37N lo hi) :
    (row37 i0 lo hi v : ℕ) = (t37Blk lo hi v).1 := by
  have b := t37Blk_bounds hlo hv
  have h : (t37Blk lo hi v).1 < L.B := by omega
  unfold row37
  simp only [h, ↓reduceDIte]

public theorem dictArm37_spec {m0 m : Mem w} {E lo hi top U R WS WB NR TR VB S DB R0 RP v : ℕ}
    {rep : ℕ → Fin n} {q : ℕ → ℕ} {lab lv rv : ℕ → ℕ → ℕ}
    (lay : DrvLay37 w E (t37N lo hi) top U R WS WB NR TR DB R0 RP n L.B)
    (env : DrvEnv37 L G Δ i0 m0 E lo hi top U R WS WB NR TR VB S DB R0 RP rep)
    (hlo : lo < hi) (hB : hi ≤ L.B) (hv : v < t37N lo hi)
    (zle : ∀ i : Fin L.B, lo ≤ (i : ℕ) → (i : ℕ) < hi → ∀ t, t < top →
      G.dist (L.bdAt i0) (rep t) ≤ G.dist (L.bdAt i) (rep t) + 2 * Δ)
    (r0Lt : ∀ t, t < top → G.dist (L.bdAt i0) (rep t) < 2 ^ w)
    (zU : ∀ i : Fin L.B, lo ≤ (i : ℕ) → (i : ℕ) < hi → ∀ t, t < top →
      L.classKey G Δ i0 i (rep t) < U)
    (ro : ∀ x, x < 2 ^ w → ¬ drvW37 E WB WS NR (t37N lo hi) x →
      m (BitVec.ofNat w x) = m0 (BitVec.ofNat w x))
    (nodes : ∀ u, u < v → DNode37 L G Δ i0 m lo hi top rep WB WS NR DB q lab lv rv u)
    (k6 : Holds m (E + 6) (if t37IsLf lo hi v then 0 else 1))
    (raC : Holds m (E + 1) (NR + 8 * v)) (taC : Holds m (E + 2) (TR + 4 * v))
    (aC : Holds m (E + 3) (WB + v * WS)) (s33 : Holds m (E + 33) (WB + v * WS))
    (s34 : Holds m (E + 34) (WB + v * WS + top))
    (s36 : Holds m (E + 36) (WB + v * WS + 2 * top + 1))
    (s37 : Holds m (E + 37) (WB + v * WS + 3 * top + 4))
    (s45 : Holds m (E + 45) (WB + v * WS + 4 * top + 6))
    (s38 : Holds m (E + 38) (WB + v * WS + 5 * top + 6))
    (s46 : Holds m (E + 46) (WB + v * WS + 8 * top + 6))
    (s47 : Holds m (E + 47) (WB + v * WS + 9 * top + 6))
    (s16 : Holds m (E + 16) (WB + v * WS + 9 * top + 6)) (s20 : Holds m (E + 20) top) :
    MemSpec (iteCell (E + 6) (leafArm37 E) (joinArm37 E)) m fun c m' ↦
      (∃ qv : ℕ, ∃ labv lvv rvv : ℕ → ℕ,
        DArm37 L G Δ i0 m' lo hi top rep E WB WS NR DB lab v qv labv lvv rvv) ∧
      FrameOn (fun x ↦ x = E + 7 ∨ x = E + 8 ∨ x = E + 17 ∨ x = E + 18 ∨
        (E + 20 ≤ x ∧ x < E + 31) ∨ (E + 39 ≤ x ∧ x < E + 67) ∨
        (WB + v * WS ≤ x ∧ x < WB + v * WS + 10 * top + 6) ∨ x = NR + 8 * v + 4) m m' ∧
      c ≤ (20 * top + 23) * R + 434 * top + 221 := by
  obtain ⟨rp1, rp2, db1, db2, r01, r02, tr1, tr2, nr, win, fits, kPos, topU, digits, room⟩ := lay
  have sv : WB + v * WS + WS ≤ WB + t37N lo hi * WS := stride37_le hv
  have rd : ∀ x y, x < 2 ^ w → ¬ drvW37 E WB WS NR (t37N lo hi) x → Holds m0 x y → Holds m x y :=
    fun x y hx h hy ↦ by rw [Holds, ro x hx h]; exact hy
  have blk : PrBlock37 m (E + 31) top U R (WB + v * WS) (WB + v * WS + top)
      (WB + v * WS + 2 * top + 1) (WB + v * WS + 3 * top + 4) (WB + v * WS + 4 * top + 6)
      (WB + v * WS + 5 * top + 6) (WB + v * WS + 8 * top + 6) (WB + v * WS + 9 * top + 6) :=
    ⟨rd _ _ (by omega) (by unfold drvW37; omega) env.kC,
      rd _ _ (by omega) (by unfold drvW37; omega) env.uC, s33, s34,
      rd _ _ (by omega) (by unfold drvW37; omega) env.rC, s36, s37, s38, s45, s46, s47⟩
  have pl : PrLay37 w (E + 31) top U R (WB + v * WS) (WB + v * WS + top)
      (WB + v * WS + 2 * top + 1) (WB + v * WS + 3 * top + 4) (WB + v * WS + 4 * top + 6)
      (WB + v * WS + 5 * top + 6) (WB + v * WS + 8 * top + 6) (WB + v * WS + 9 * top + 6) :=
    ⟨kPos, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, digits, room⟩
  have rc := env.recs v hv
  have wsC := rd _ _ (by omega) (by unfold drvW37; omega) env.wsC
  have wjC := rd _ _ (by omega) (by unfold drvW37; omega) env.wjC
  cases hb : t37IsLf lo hi v with
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at k6
    refine MemSpec.iteCell_nonzero k6 (ofNat_word_ne_zero (by norm_num) (by omega)) ?_ (by omega)
    obtain ⟨e, -, c1v, c2v⟩ := t37_int_blk (B := L.B) hlo hv hb
    have n1 := nodes _ c1v
    have n2 := nodes _ c2v
    have q1 := n1.qle
    have q2 := n2.qle
    have st1 : WB + t37C1 lo hi v * WS + WS ≤ WB + v * WS := stride37_le c1v
    have st2 : WB + t37C2 lo hi v * WS + WS ≤ WB + v * WS := stride37_le c2v
    have c1C : Holds m (TR + 4 * v + 2) (t37C1 lo hi v) :=
      rd _ _ (by omega) (by unfold drvW37; omega) rc.cC1
    have c2C : Holds m (TR + 4 * v + 3) (t37C2 lo hi v) :=
      rd _ _ (by omega) (by unfold drvW37; omega) rc.cC2
    have ea : ∀ c t, WB + 4 * top + 6 + c * WS + t = WB + c * WS + 4 * top + 6 + t :=
      fun c t ↦ by ring
    refine MemSpec.mono (joinArm37_spec L G Δ i0 (rep := rep) (E := E) (RA := NR + 8 * v)
      (TA := TR + 4 * v) (A := WB + v * WS) (U := U) (R := R) (WS := WS)
      (WJ := WB + 4 * top + 6) n1.dict n2.dict (by omega) (by omega) blk pl
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      raC taC aC wsC wjC s16 s20 s34 c1C c2C
      (fun t ht ↦ by rw [ea]; exact n1.labC t ht) (fun t ht ↦ by rw [ea]; exact n2.labC t ht)) ?_
    rintro c m' ⟨qv, labv, d, hJ, hq, hinv, h4, f, hc⟩
    obtain ⟨lf, rg, hlr, elr⟩ := project37_join_dense L G Δ i0 n1.dict n2.dict d hinv
    have eb : blk37 L.B lo hi v =
        blk37 L.B lo hi (t37C1 lo hi v) ∪ blk37 L.B lo hi (t37C2 lo hi v) := e
    refine ⟨⟨qv, labv, lf, rg, by rw [eb]; exact d, IsDict37.q_le d, hJ, hq, fun j hj ↦ (hlr j hj).1,
      fun _ j hj ↦ (hlr j hj).2, fun h ↦ by simp [hb] at h, fun _ t ht ↦ (elr t ht).1,
      fun _ t ht ↦ (elr t ht).2, by simp only [fb37, hb]; exact h4⟩,
      f.mono fun x hx ↦ by omega, by omega⟩
  | true =>
    rw [hb] at k6
    refine MemSpec.iteCell_zero k6 ?_ (by omega)
    have bnd := t37Blk_bounds hlo hv
    have hrow := row37_val L i0 hlo hB hv
    have eb : blk37 L.B lo hi v = {row37 i0 lo hi v} := t37_leaf_blk hlo hv hb _ hrow
    have rowB : (row37 i0 lo hi v : ℕ) + 1 ≤ L.B := by omega
    have mn := Nat.mul_le_mul_right n rowB
    rw [add_mul, one_mul] at mn
    have loC : Holds m (TR + 4 * v) (row37 i0 lo hi v) := by
      rw [hrow]; exact rd _ _ (by omega) (by unfold drvW37; omega) rc.cLo
    refine MemSpec.mono (leafArm37_spec L G Δ i0 (row37 i0 lo hi v) (rep := rep) (E := E)
      (RA := NR + 8 * v) (TA := TR + 4 * v) (A := WB + v * WS) (U := U) (R := R) (RP := RP)
      (DB := DB) (R0 := R0) blk pl
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (zle _ (by omega) (by omega)) r0Lt (zU _ (by omega) (by omega))
      raC taC aC (rd _ _ (by omega) (by unfold drvW37; omega) env.nC)
      (rd _ _ (by omega) (by unfold drvW37; omega) env.dbC)
      (rd _ _ (by omega) (by unfold drvW37; omega) env.r0c)
      (rd _ _ (by omega) (by unfold drvW37; omega) env.d2C)
      (rd _ _ (by omega) (by unfold drvW37; omega) env.rpc)
      (rd _ _ (by omega) (by unfold drvW37; omega) env.zC) s20 s34 loC
      (fun t ht ↦ rd _ _ (by omega) (by unfold drvW37; omega) (env.rpC t ht))
      (fun x ↦ by
        have := x.2
        exact rd _ _ (by omega) (by unfold drvW37; omega) (env.dC _ x))
      (fun x ↦ by
        have := x.2
        exact rd _ _ (by omega) (by unfold drvW37; omega) (env.r0C x))) ?_
    rintro c m' ⟨qv, labv, d, hJ, hq, hinv, h4, f, hc⟩
    obtain ⟨zv, hz, ez⟩ := project37_leaf_dense L G Δ i0 (row37 i0 lo hi v) d hinv
    refine ⟨⟨qv, labv, zv, fun _ ↦ 0, by rw [eb]; exact d, IsDict37.q_le d, hJ, hq, hz,
      fun h ↦ by simp [hb] at h, fun _ t ht ↦ ez t ht, fun h ↦ by simp [hb] at h, fun h ↦ by simp [hb] at h,
      by simp only [fb37, hb, ↓reduceIte]; exact h4⟩,
      f.mono fun x hx ↦ by omega, by omega⟩

end Arm

section Driver

variable {w n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n)) (Δ : ℕ) (i0 : Fin L.B)

@[expose] public def DInv37 (m0 m : Mem w) (E lo hi top WS WB NR TR DB : ℕ) (rep : ℕ → Fin n)
    (i : ℕ) : Prop :=
  i ≤ t37N lo hi ∧ Holds m E i ∧ Holds m (E + 1) (NR + 8 * (t37N lo hi - i)) ∧
    Holds m (E + 2) (TR + 4 * (t37N lo hi - i)) ∧ Holds m (E + 3) (WB + (t37N lo hi - i) * WS) ∧
    FrameOn (drvW37 E WB WS NR (t37N lo hi)) m0 m ∧
    ∃ q : ℕ → ℕ, ∃ lab lv rv : ℕ → ℕ → ℕ,
      ∀ u, u < t37N lo hi - i → DNode37 L G Δ i0 m lo hi top rep WB WS NR DB q lab lv rv u

public theorem DNode37.of_arm {m : Mem w} {lo hi top : ℕ} {rep : ℕ → Fin n} {E WB WS NR DB : ℕ}
    {q : ℕ → ℕ} {lab lv rv : ℕ → ℕ → ℕ} {v qv : ℕ} {labv lvv rvv : ℕ → ℕ}
    (a : DArm37 L G Δ i0 m lo hi top rep E WB WS NR DB lab v qv labv lvv rvv)
    (hc : t37IsLf lo hi v = false → t37C1 lo hi v ≠ v ∧ t37C2 lo hi v ≠ v)
    (t4 : Holds m (NR + 8 * v + 1) qv) (t5 : Holds m (NR + 8 * v + 3) (WB + v * WS + 8 * top + 6)) :
    DNode37 L G Δ i0 m lo hi top rep WB WS NR DB (fun x ↦ if x = v then qv else q x)
      (fun x ↦ if x = v then labv else lab x) (fun x ↦ if x = v then lvv else lv x)
      (fun x ↦ if x = v then rvv else rv x) v := by
  obtain ⟨d1, d2, d3, -, d5, d6, d7, d8, d9, d10⟩ := a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, d10⟩ <;> try simp only [↓reduceIte]
  · exact d1
  · exact d2
  · exact d3
  · exact d5
  · exact d6
  · exact d7
  · intro hb t ht
    simp only [(hc hb).1, ↓reduceIte]
    exact d8 hb t ht
  · intro hb t ht
    simp only [(hc hb).2, ↓reduceIte]
    exact d9 hb t ht
  · exact t4
  · exact t5

public theorem dictBody37_step {m0 m : Mem w}
    {E lo hi top U R WS WB NR TR VB S DB R0 RP i : ℕ} {rep : ℕ → Fin n}
    (lay : DrvLay37 w E (t37N lo hi) top U R WS WB NR TR DB R0 RP n L.B)
    (env : DrvEnv37 L G Δ i0 m0 E lo hi top U R WS WB NR TR VB S DB R0 RP rep)
    (hlo : lo < hi) (hB : hi ≤ L.B)
    (zle : ∀ i : Fin L.B, lo ≤ (i : ℕ) → (i : ℕ) < hi → ∀ t, t < top →
      G.dist (L.bdAt i0) (rep t) ≤ G.dist (L.bdAt i) (rep t) + 2 * Δ)
    (r0Lt : ∀ t, t < top → G.dist (L.bdAt i0) (rep t) < 2 ^ w)
    (zU : ∀ i : Fin L.B, lo ≤ (i : ℕ) → (i : ℕ) < hi → ∀ t, t < top →
      L.classKey G Δ i0 i (rep t) < U)
    (I : DInv37 L G Δ i0 m0 m E lo hi top WS WB NR TR DB rep (i + 1)) :
    MemSpec (dictBody37 E) m fun c m' ↦
      DInv37 L G Δ i0 m0 m' E lo hi top WS WB NR TR DB rep i ∧
        c ≤ (20 * top + 23) * R + 434 * top + 360 := by
  obtain ⟨hle, cnt, raC, taC, aC, fr, q, lab, lv, rv, nodes⟩ := I
  obtain ⟨v, hvd⟩ : ∃ v, t37N lo hi - (i + 1) = v := ⟨_, rfl⟩
  rw [hvd] at raC taC aC nodes
  have hv : v < t37N lo hi := by omega
  have hNi : t37N lo hi - i = v + 1 := by omega
  have lay' := lay
  obtain ⟨rp1, rp2, db1, db2, r01, r02, tr1, tr2, nr, win, fits, kPos, topU, digits, room⟩ := lay'
  have sv : WB + v * WS + WS ≤ WB + t37N lo hi * WS := stride37_le hv
  have ro : ∀ x, x < 2 ^ w → ¬ drvW37 E WB WS NR (t37N lo hi) x →
      m (BitVec.ofNat w x) = m0 (BitVec.ofNat w x) := fun x hx h ↦ fr.read hx h
  have kind : Holds m (NR + 8 * v) (if t37IsLf lo hi v then 0 else 1) := by
    rw [Holds, ro _ (by omega) (by unfold drvW37; omega)]; exact (env.recs v hv).kind
  have tC : Holds m (E + 5) top := by
    rw [Holds, ro _ (by omega) (by unfold drvW37; omega)]; exact env.topC
  unfold dictBody37
  refine MemSpec.bind (dictSetup37_spec raC kind aC tC (by omega) (by omega)) ?_
  rintro c₁ m₁ ⟨k6, s33, s34, s36, s37, s45, s38, s15, s16, s46, s47, s20, f₁, hc₁⟩
  have ro₁ : ∀ x, x < 2 ^ w → ¬ drvW37 E WB WS NR (t37N lo hi) x →
      m₁ (BitVec.ofNat w x) = m0 (BitVec.ofNat w x) := fun x hx h ↦
    (f₁.read hx (by unfold drvW37 at h; omega)).trans (ro x hx h)
  have nodes₁ : ∀ u, u < v → DNode37 L G Δ i0 m₁ lo hi top rep WB WS NR DB q lab lv rv u :=
    fun u hu ↦ by
      have := stride37_le (WB := WB) (WS := WS) hu
      exact DNode37.of_frame L G Δ i0 (nodes u hu) f₁ (by omega) (by omega)
        (fun x hx ↦ by omega)
  refine MemSpec.bind (dictArm37_spec L G Δ i0 lay env hlo hB hv zle r0Lt zU ro₁ nodes₁ k6
    (raC.frameOn f₁ (by omega) (by omega)) (taC.frameOn f₁ (by omega) (by omega))
    (aC.frameOn f₁ (by omega) (by omega)) s33 s34 s36 s37 s45 s38 s46 s47 s16 s20) ?_
  rintro c₂ m₂ ⟨⟨qv, labv, lvv, rvv, a⟩, f₂, hc₂⟩
  have cnt₂ : Holds m₂ E (i + 1) :=
    (cnt.frameOn f₁ (by omega) (by omega)).frameOn f₂ (by omega) (by omega)
  have ra₂ : Holds m₂ (E + 1) (NR + 8 * v) :=
    (raC.frameOn f₁ (by omega) (by omega)).frameOn f₂ (by omega) (by omega)
  have ta₂ : Holds m₂ (E + 2) (TR + 4 * v) :=
    (taC.frameOn f₁ (by omega) (by omega)).frameOn f₂ (by omega) (by omega)
  have a₂ : Holds m₂ (E + 3) (WB + v * WS) :=
    (aC.frameOn f₁ (by omega) (by omega)).frameOn f₂ (by omega) (by omega)
  have ws₂ : Holds m₂ (E + 4) WS := by
    have h : Holds m₁ (E + 4) WS := by
      rw [Holds, ro₁ _ (by omega) (by unfold drvW37; omega)]; exact env.wsC
    exact h.frameOn f₂ (by omega) (by omega)
  have lb₂ : Holds m₂ (E + 15) (WB + v * WS + 8 * top + 6) := s15.frameOn f₂ (by omega) (by omega)
  refine MemSpec.mono (dictTail37_spec cnt₂ ra₂ ta₂ a₂ ws₂ lb₂ a.qC (by omega) (by omega)) ?_
  rintro c₃ m₃ ⟨t0, t1, t2, t3, t4, t5, f₃, hc₃⟩
  have hcv : t37IsLf lo hi v = false → t37C1 lo hi v ≠ v ∧ t37C2 lo hi v ≠ v := fun hb ↦ by
    obtain ⟨-, -, h1, h2⟩ := t37_int_blk (B := L.B) hlo hv hb
    omega
  refine ⟨⟨by omega, t0, ?_, ?_, ?_, ?_, fun x ↦ if x = v then qv else q x,
    fun x ↦ if x = v then labv else lab x, fun x ↦ if x = v then lvv else lv x,
    fun x ↦ if x = v then rvv else rv x, fun u hu ↦ ?_⟩, by omega⟩
  · rw [hNi, show NR + 8 * (v + 1) = NR + 8 * v + 8 by ring]; exact t1
  · rw [hNi, show TR + 4 * (v + 1) = TR + 4 * v + 4 by ring]; exact t2
  · rw [hNi, show WB + (v + 1) * WS = WB + v * WS + WS by ring]; exact t3
  · refine fr.trans (FrameOn.trans (f₁.mono fun x hx ↦ by unfold drvW37; omega)
      (FrameOn.trans (f₂.mono fun x hx ↦ by unfold drvW37; omega)
        (f₃.mono fun x hx ↦ by unfold drvW37; omega)))
  · by_cases huv : u = v
    · subst huv
      have a₃ : DArm37 L G Δ i0 m₃ lo hi top rep E WB WS NR DB lab u qv labv lvv rvv := by
        have ql := a.qle
        obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := a
        exact ⟨d1, d2, fun t ht ↦ (d3 t ht).frameOn f₃ (by omega) (by omega),
          d4.frameOn f₃ (by omega) (by omega),
          fun j hj ↦ (d5 j hj).frameOn f₃ (by omega) (by omega),
          fun hb j hj ↦ (d6 hb j hj).frameOn f₃ (by omega) (by omega), d7, d8, d9,
          d10.frameOn f₃ (by omega) (by omega)⟩
      exact DNode37.of_arm L G Δ i0 a₃ hcv t4 t5
    · have hu' : u < v := by omega
      have := stride37_le (WB := WB) (WS := WS) hu'
      have hc : t37IsLf lo hi u = false → t37C1 lo hi u ≠ v ∧ t37C2 lo hi u ≠ v := fun hb ↦ by
        obtain ⟨-, -, h1, h2⟩ := t37_int_blk (B := L.B) hlo (show u < t37N lo hi by omega) hb
        omega
      refine DNode37.update L G Δ i0 ?_ huv hc qv labv lvv rvv
      refine DNode37.of_frame L G Δ i0 (DNode37.of_frame L G Δ i0 (nodes₁ u hu') f₂
        (by omega) (by omega) (fun x hx ↦ by omega)) f₃ (by omega) (by omega)
        (fun x hx ↦ by omega)

public theorem dict37Driver_spec {m : Mem w}
    {E lo hi top U R WS WB NR TR VB S DB R0 RP : ℕ} {rep : ℕ → Fin n}
    (lay : DrvLay37 w E (t37N lo hi) top U R WS WB NR TR DB R0 RP n L.B)
    (env : DrvEnv37 L G Δ i0 m E lo hi top U R WS WB NR TR VB S DB R0 RP rep)
    (hlo : lo < hi) (hB : hi ≤ L.B)
    (zle : ∀ i : Fin L.B, lo ≤ (i : ℕ) → (i : ℕ) < hi → ∀ t, t < top →
      G.dist (L.bdAt i0) (rep t) ≤ G.dist (L.bdAt i) (rep t) + 2 * Δ)
    (r0Lt : ∀ t, t < top → G.dist (L.bdAt i0) (rep t) < 2 ^ w)
    (zU : ∀ i : Fin L.B, lo ≤ (i : ℕ) → (i : ℕ) < hi → ∀ t, t < top →
      L.classKey G Δ i0 i (rep t) < U)
    (cnt : Holds m E (t37N lo hi)) (c1 : Holds m (E + 1) NR) (c2 : Holds m (E + 2) TR)
    (c3 : Holds m (E + 3) WB) :
    MemSpec (dict37Driver E) m fun c m' ↦
      (∃ q : ℕ → ℕ, ∃ lab lv rv : ℕ → ℕ → ℕ,
        ∀ u, u < t37N lo hi → DNode37 L G Δ i0 m' lo hi top rep WB WS NR DB q lab lv rv u) ∧
      FrameOn (drvW37 E WB WS NR (t37N lo hi)) m m' ∧
      c ≤ ((20 * top + 23) * R + 434 * top + 364) * t37N lo hi + 3 := by
  have := lay.fits; have := lay.nr; have := lay.tr1; have := lay.tr2
  refine MemSpec.mono (MemSpec.countdown_const (c := (20 * top + 23) * R + 434 * top + 360)
    (fun i m' ↦ DInv37 L G Δ i0 m m' E lo hi top WS WB NR TR DB rep i) (by omega)
    (fun i m' I ↦ ⟨by have := I.1; omega, I.2.1⟩)
    (fun i m' I ↦ dictBody37_step L G Δ i0 lay env hlo hB zle r0Lt zU I) (N := t37N lo hi) ?_) ?_
  · refine ⟨le_rfl, cnt, by simpa using c1, by simpa using c2, by simpa using c3,
      FrameOn.refl _ _, fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun u hu ↦ by omega⟩
  · rintro c m' ⟨⟨-, -, -, -, -, f, q, lab, lv, rv, nodes⟩, hc⟩
    refine ⟨⟨q, lab, lv, rv, fun u hu ↦ nodes u (by omega)⟩, f, ?_⟩
    have e : ((20 * top + 23) * R + 434 * top + 360 + 4) * t37N lo hi + 3 =
        ((20 * top + 23) * R + 434 * top + 364) * t37N lo hi + 3 := by ring
    omega

end Driver

section Bridge

variable {w n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n)) (Δ : ℕ) (i0 : Fin L.B)

public theorem T37Rec.of_drv {m m' : Mem w} {E WB WS NR TR VB S lo hi v : ℕ}
    (r : T37Rec m TR NR VB S lo hi v) (f : FrameOn (drvW37 E WB WS NR (t37N lo hi)) m m')
    (hv : v < t37N lo hi) (h1 : E + 67 ≤ TR) (h2 : TR + 4 * t37N lo hi ≤ NR)
    (h3 : NR + 8 * t37N lo hi ≤ WB) (fits : WB < 2 ^ w) : T37Rec m' TR NR VB S lo hi v :=
  ⟨r.cLo.frameOn f (by omega) (by unfold drvW37; omega),
    r.cHi.frameOn f (by omega) (by unfold drvW37; omega),
    r.cC1.frameOn f (by omega) (by unfold drvW37; omega),
    r.cC2.frameOn f (by omega) (by unfold drvW37; omega),
    r.kind.frameOn f (by omega) (by unfold drvW37; omega),
    r.vb.frameOn f (by omega) (by unfold drvW37; omega),
    r.vb1.frameOn f (by omega) (by unfold drvW37; omega),
    r.vb2.frameOn f (by omega) (by unfold drvW37; omega)⟩

public theorem dnodes_treeDict {m : Mem w} {lo hi top WB WS NR DB : ℕ} {rep : ℕ → Fin n}
    {q : ℕ → ℕ} {lab lv rv : ℕ → ℕ → ℕ} (hlo : lo < hi) (hB : hi ≤ L.B)
    (nodes : ∀ u, u < t37N lo hi → DNode37 L G Δ i0 m lo hi top rep WB WS NR DB q lab lv rv u) :
    TreeDict37 L G Δ i0 top (t37N lo hi) rep (t37IsLf lo hi) (row37 i0 lo hi) (blk37 L.B lo hi) q
      (t37C1 lo hi) (t37C2 lo hi) lab lv lv rv :=
  ⟨fun v hv ↦ (nodes v hv).dict,
    fun _ hv hb ↦ t37_leaf_blk hlo hv hb _ (row37_val L i0 hlo hB hv),
    fun v hv hb ↦ (nodes v hv).leafInv hb,
    fun _ hv hb ↦ (t37_int_blk hlo hv hb).1,
    fun _ hv _ ↦ t37_blk_nonempty hlo (t37C_lt hv).1 hB,
    fun _ hv _ ↦ t37_blk_nonempty hlo (t37C_lt hv).2 hB,
    fun _ hv hb ↦ (t37_int_blk (B := L.B) hlo hv hb).2.2.1,
    fun _ hv hb ↦ (t37_int_blk (B := L.B) hlo hv hb).2.2.2,
    fun v hv hb ↦ (nodes v hv).lfInv hb,
    fun v hv hb ↦ (nodes v hv).rgInv hb⟩

public theorem dnodes_evNodes {m : Mem w} {lo hi top WB WS NR TR VB S DB : ℕ}
    {rep : ℕ → Fin n} {q : ℕ → ℕ} {lab lv rv : ℕ → ℕ → ℕ} (s : Fin n)
    (nodes : ∀ u, u < t37N lo hi → DNode37 L G Δ i0 m lo hi top rep WB WS NR DB q lab lv rv u)
    (recs : ∀ v, v < t37N lo hi → T37Rec m TR NR VB S lo hi v)
    (dC : ∀ (i : Fin L.B) (x : Fin n), Holds m (DB + i * n + x) (G.dist (L.bdAt i) x)) :
    EvNodes37 m (t37N lo hi) NR VB S s (t37IsLf lo hi) q
      (fun v ↦ WB + v * WS + 8 * top + 6) (fb37 n i0 lo hi DB WB WS top) (t37C1 lo hi)
      (t37C2 lo hi) (fun v ↦ G.dist (L.bdAt (row37 i0 lo hi v)) s) lv lv rv :=
  ⟨fun v hv ↦ (recs v hv).kind, fun v hv ↦ (nodes v hv).qC, fun v hv ↦ (recs v hv).vb,
    fun v hv ↦ (nodes v hv).faC, fun v hv ↦ (nodes v hv).fbC, fun v hv ↦ (recs v hv).vb1,
    fun v hv ↦ (recs v hv).vb2,
    fun v _ hb ↦ by simp only [fb37, hb, ↓reduceIte]; exact dC _ s,
    fun v hv _ j hj ↦ (nodes v hv).lvC j hj, fun v hv _ j hj ↦ (nodes v hv).lvC j hj,
    fun v hv hb j hj ↦ by
      simp only [fb37, hb, Bool.false_eq_true, ↓reduceIte]; exact (nodes v hv).rvC hb j hj⟩

public theorem dnodes_evLay {m : Mem w} {E' lo hi top WB WS NR DB VB S : ℕ}
    {rep : ℕ → Fin n} {q : ℕ → ℕ} {lab lv rv : ℕ → ℕ → ℕ} (s : Fin n) (hlo : lo < hi)
    (hB : hi ≤ L.B)
    (nodes : ∀ u, u < t37N lo hi → DNode37 L G Δ i0 m lo hi top rep WB WS NR DB q lab lv rv u)
    (h1 : E' + 16 ≤ NR) (h2 : NR + 8 * t37N lo hi ≤ WB) (h3 : E' + 16 ≤ DB)
    (h4 : DB + L.B * n ≤ NR) (win : 10 * top + 6 ≤ WS) (h5 : WB + t37N lo hi * WS ≤ VB)
    (fits : VB + t37N lo hi * S < 2 ^ w) (hS : top ≤ S) :
    EvLay37 w E' (t37N lo hi) NR VB S s (t37IsLf lo hi) q (fun v ↦ WB + v * WS + 8 * top + 6)
      (fb37 n i0 lo hi DB WB WS top) (t37C1 lo hi) (t37C2 lo hi) lv rv := by
  have st : ∀ v, v < t37N lo hi → WB + v * WS + WS ≤ VB := fun v hv ↦ by
    have := stride37_le (WB := WB) (WS := WS) hv
    omega
  refine ⟨h1, by omega, fits, fun v hv ↦ ((nodes v hv).qle).trans hS, fun v hv ↦ by omega,
    fun v hv ↦ by have := (nodes v hv).qle; have := st v hv; omega, fun v hv ↦ ?_,
    fun v hv hb ↦ ?_, fun v hv hb ↦ ?_, fun v hv hb ↦ (t37_int_blk (B := L.B) hlo hv hb).2.2.1,
    fun v hv hb ↦ (t37_int_blk (B := L.B) hlo hv hb).2.2.2, fun v hv hb j hj ↦ ?_,
    fun v hv hb j hj ↦ ?_⟩
  · unfold fb37
    split_ifs <;> omega
  · have := (nodes v hv).qle; have := st v hv
    simp only [fb37, hb, Bool.false_eq_true, ↓reduceIte]
    omega
  · have hrow := row37_val L i0 hlo hB hv
    have b := t37Blk_bounds hlo hv
    have mn := Nat.mul_le_mul_right n (show (row37 i0 lo hi v : ℕ) + 1 ≤ L.B by omega)
    rw [add_mul, one_mul] at mn
    have := s.2
    simp only [fb37, hb, ↓reduceIte]
    omega
  · obtain ⟨t, ht, rfl⟩ := (nodes v hv).dict.2.2 j hj
    rw [(nodes v hv).lfInv hb t ht]
    exact (nodes _ (t37C_lt hv).1).dict.2.1 t ht
  · obtain ⟨t, ht, rfl⟩ := (nodes v hv).dict.2.2 j hj
    rw [(nodes v hv).rgInv hb t ht]
    exact (nodes _ (t37C_lt hv).2).dict.2.1 t ht

public theorem t37Blk_root {lo hi : ℕ} : t37Blk lo hi (t37N lo hi - 1) = (lo, hi) := by
  unfold t37Blk t37At
  rw [show t37N lo hi - 1 - (t37N lo hi - 1) = 0 by omega]
  rfl

public theorem t37N_pos {lo hi : ℕ} (h : lo < hi) : 0 < t37N lo hi := by
  unfold t37N; omega

end Bridge

@[expose] public def srcBody37 (E : ℕ) : Stmt :=
  .seq (derefWordCell (E + 1) 0 (E + 13))
  (.seq (copyWordCell (E + 3) (E + 39))
  (.seq (copyWordCell (E + 4) (E + 40))
  (.seq (copyWordCell (E + 13) (E + 41))
  (.seq (copyWordCell (E + 5) (E + 16))
  (.seq (copyWordCell (E + 6) (E + 17))
  (.seq (copyWordCell (E + 7) (E + 18))
  (.seq (copyWordCell (E + 12) (E + 19))
  (.seq (copyWordCell (E + 8) (E + 20))
  (.seq (copyWordCell (E + 9) (E + 21))
  (.seq (copyWordCell (E + 10) (E + 22))
  (.seq (copyWordCell (E + 11) (E + 23))
  (.seq (outsideShared37 (E + 39) (E + 16))
  (.seq (storeWordDeref (E + 19) (E + 2) 0)
  (.seq (addConstCell (E + 1) (E + 1) 1)
  (.seq (addConstCell (E + 2) (E + 2) 1) (subConstCell E E 1))))))))))))))))

@[expose] public def srcLoop37 (E : ℕ) : Stmt := whileCell E (srcBody37 E)

@[expose] public def srcW37 (E VB N S OUT k x : ℕ) : Prop :=
  (E ≤ x ∧ x < E + 3) ∨ x = E + 13 ∨ (E + 16 ≤ x ∧ x < E + 27) ∨ (E + 39 ≤ x ∧ x < E + 55) ∨
    (VB ≤ x ∧ x < VB + N * S) ∨ (OUT ≤ x ∧ x < OUT + k)

section Source

variable {w : ℕ}

public theorem EvNodes37.of_frame {E N NR VB S s : ℕ} {isLf : ℕ → Bool}
    {q fa fb c1 c2 ds : ℕ → ℕ} {zv lf rg : ℕ → ℕ → ℕ} {m m' : Mem w} {W : ℕ → Prop}
    (env : EvNodes37 m N NR VB S s isLf q fa fb c1 c2 ds zv lf rg)
    (lay : EvLay37 w E N NR VB S s isLf q fa fb c1 c2 lf rg) (f : FrameOn W m m')
    (hW : ∀ x, E + 16 ≤ x → x < VB → ¬ W x) :
    EvNodes37 m' N NR VB S s isLf q fa fb c1 c2 ds zv lf rg := by
  obtain ⟨ctrlNR, hNR, fits, qS, faLo, faHi, fbLo, fbHi, rowHi, -, -, -, -⟩ := lay
  exact ⟨fun v hv ↦ (env.kindC v hv).frameOn f (by omega) (hW _ (by omega) (by omega)),
    fun v hv ↦ (env.qC v hv).frameOn f (by omega) (hW _ (by omega) (by omega)),
    fun v hv ↦ (env.vbC v hv).frameOn f (by omega) (hW _ (by omega) (by omega)),
    fun v hv ↦ (env.faC v hv).frameOn f (by omega) (hW _ (by omega) (by omega)),
    fun v hv ↦ (env.fbC v hv).frameOn f (by omega) (hW _ (by omega) (by omega)),
    fun v hv ↦ (env.c1C v hv).frameOn f (by omega) (hW _ (by omega) (by omega)),
    fun v hv ↦ (env.c2C v hv).frameOn f (by omega) (hW _ (by omega) (by omega)),
    fun v hv hb ↦ by
      have := rowHi v hv hb; have := fbLo v hv
      exact (env.dsC v hv hb).frameOn f (by omega) (hW _ (by omega) (by omega)),
    fun v hv hb j hj ↦ by
      have := faHi v hv; have := faLo v hv
      exact (env.zC v hv hb j hj).frameOn f (by omega) (hW _ (by omega) (by omega)),
    fun v hv hb j hj ↦ by
      have := faHi v hv; have := faLo v hv
      exact (env.lC v hv hb j hj).frameOn f (by omega) (hW _ (by omega) (by omega)),
    fun v hv hb j hj ↦ by
      have := fbHi v hv hb; have := fbLo v hv
      exact (env.rC v hv hb j hj).frameOn f (by omega) (hW _ (by omega) (by omega))⟩

variable {n : ℕ} (L : StaticData74 n) {G : SimpleGraph (Fin n)} {Δ : ℕ}

@[expose] public noncomputable def outVal37 (p : Fin L.count) (cap top : ℕ) (rep : ℕ → Fin n)
    (s : Fin n) : ℕ :=
  ((range top).image rep).sup fun r ↦ L.viaBd G p cap s r

public theorem srcLoop37_spec (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count} {i0 : Fin L.B}
    (hi0 : i0 ∈ L.pieceBd p) (cap : ℕ) {top N root k : ℕ} {rep : ℕ → Fin n}
    {isLf : ℕ → Bool} {row : ℕ → Fin L.B} {blk : ℕ → Finset (Fin L.B)}
    {q c1 c2 fa fb : ℕ → ℕ} {lab zv lf rg : ℕ → ℕ → ℕ} {src : ℕ → Fin n}
    {E NR VB S RP JR R0 SRC OUT : ℕ} {m : Mem w}
    (td : TreeDict37 L G Δ i0 top N rep isLf row blk q c1 c2 lab zv lf rg)
    (envS : ∀ s : Fin n, EvNodes37 m N NR VB S s isLf q fa fb c1 c2
      (fun v ↦ G.dist (L.bdAt (row v)) s) zv lf rg)
    (layS : ∀ s : Fin n, EvLay37 w (E + 39) N NR VB S s isLf q fa fb c1 c2 lf rg)
    (valLt : ∀ s : Fin n, ∀ v, v < N → ∀ t, t < top →
      bdMinKey L G Δ i0 s (blk v) (rep t) < 2 ^ w)
    (hroot : root < N) (hblk : blk root = L.pieceBd p)
    (rp1 : E + 55 ≤ RP) (rp2 : RP + top ≤ VB) (jr1 : E + 55 ≤ JR) (jr2 : JR + top ≤ VB)
    (r01 : E + 55 ≤ R0) (r02 : R0 + n ≤ VB) (sr1 : E + 55 ≤ SRC) (sr2 : SRC + k ≤ VB)
    (out1 : VB + N * S ≤ OUT) (out2 : OUT + k < 2 ^ w)
    (sumLt : ∀ s : Fin n, ∀ t, t < top →
      G.dist (L.bdAt i0) (rep t) + bdMinKey L G Δ i0 s (L.pieceBd p) (rep t) < 2 ^ w)
    (D2Lt : 2 * Δ < 2 ^ w) (capLt : cap < 2 ^ w)
    (cnt : Holds m E k) (c1C : Holds m (E + 1) SRC) (c2C : Holds m (E + 2) OUT)
    (c3 : Holds m (E + 3) N) (c4 : Holds m (E + 4) NR) (c5 : Holds m (E + 5) top)
    (c6 : Holds m (E + 6) RP) (c7 : Holds m (E + 7) JR) (c8 : Holds m (E + 8) R0)
    (c9 : Holds m (E + 9) (VB + root * S)) (c10 : Holds m (E + 10) (2 * Δ))
    (c11 : Holds m (E + 11) cap) (c12 : Holds m (E + 12) 0)
    (srcC : ∀ j, j < k → Holds m (SRC + j) (src j : ℕ))
    (rpC : ∀ t, t < top → Holds m (RP + t) (rep t : ℕ))
    (lrC : ∀ t, t < top → Holds m (JR + t) (lab root t))
    (r0C : ∀ x : Fin n, Holds m (R0 + x) (G.dist (L.bdAt i0) x)) :
    MemSpec (srcLoop37 E) m fun c m' ↦
      (∀ j, j < k → Holds m' (OUT + j) (outVal37 L (G := G) p cap top rep (src j))) ∧
      FrameOn (srcW37 E VB N S OUT k) m m' ∧
      c ≤ (93 * (∑ v ∈ range N, q v) + 91 * N + 109 * top + 86) * k + 3 := by
  have hNS : VB + N * S < 2 ^ w := by omega
  refine MemSpec.mono (MemSpec.countdown_const
    (c := 93 * (∑ v ∈ range N, q v) + 91 * N + 109 * top + 82)
    (fun j m' ↦ j ≤ k ∧ Holds m' E j ∧ Holds m' (E + 1) (SRC + (k - j)) ∧
      Holds m' (E + 2) (OUT + (k - j)) ∧ FrameOn (srcW37 E VB N S OUT k) m m' ∧
      ∀ j', j' < k - j → Holds m' (OUT + j') (outVal37 L (G := G) p cap top rep (src j')))
    (by omega) (fun j m' I ↦ ⟨by omega, I.2.1⟩) ?_ (N := k) ?_) ?_
  · rintro j m₁ ⟨hle, hcnt, h1, h2, f, done⟩
    obtain ⟨jj, hjj⟩ : ∃ jj, k - (j + 1) = jj := ⟨_, rfl⟩
    rw [hjj] at h1 h2 done
    have hjk : jj < k := by omega
    have hkj : k - j = jj + 1 := by omega
    have rd : ∀ x y, x < 2 ^ w → ¬ srcW37 E VB N S OUT k x → Holds m x y → Holds m₁ x y :=
      fun x y hx h hy ↦ by rw [Holds, f.read hx h]; exact hy
    have lay := layS (src jj)
    have sC := rd _ _ (by omega) (by unfold srcW37; omega) (srcC jj hjk)
    unfold srcBody37
    mstep derefWordCell_spec (p := SRC + jj) (off := 0) (v := BitVec.ofNat w (src jj)) h1
      (by simpa using sC)
    mstep copyWordCell_spec (v := BitVec.ofNat w N)
      (by vr_read (rd _ _ (by omega) (by unfold srcW37; omega) c3))
    mstep copyWordCell_spec (v := BitVec.ofNat w NR)
      (by vr_read (rd _ _ (by omega) (by unfold srcW37; omega) c4))
    mstep copyWordCell_spec (v := BitVec.ofNat w (src jj)) (by vr_read)
    mstep copyWordCell_spec (v := BitVec.ofNat w top)
      (by vr_read (rd _ _ (by omega) (by unfold srcW37; omega) c5))
    mstep copyWordCell_spec (v := BitVec.ofNat w RP)
      (by vr_read (rd _ _ (by omega) (by unfold srcW37; omega) c6))
    mstep copyWordCell_spec (v := BitVec.ofNat w JR)
      (by vr_read (rd _ _ (by omega) (by unfold srcW37; omega) c7))
    mstep copyWordCell_spec (v := BitVec.ofNat w 0)
      (by vr_read (rd _ _ (by omega) (by unfold srcW37; omega) c12))
    mstep copyWordCell_spec (v := BitVec.ofNat w R0)
      (by vr_read (rd _ _ (by omega) (by unfold srcW37; omega) c8))
    mstep copyWordCell_spec (v := BitVec.ofNat w (VB + root * S))
      (by vr_read (rd _ _ (by omega) (by unfold srcW37; omega) c9))
    mstep copyWordCell_spec (v := BitVec.ofNat w (2 * Δ))
      (by vr_read (rd _ _ (by omega) (by unfold srcW37; omega) c10))
    mstep copyWordCell_spec (v := BitVec.ofNat w cap)
      (by vr_read (rd _ _ (by omega) (by unfold srcW37; omega) c11))
    refine MemSpec.bind (outsideShared37_spec L hc hclose hi0 cap (src jj) (E := E + 39)
      (E' := E + 16) (RP := RP) (JR := JR) (R0 := R0) td
      (EvNodes37.of_frame (envS (src jj)) lay
        (f.trans (FrameOn.mono (W := fun x ↦ x = E + 13 ∨ (E + 16 ≤ x ∧ x < E + 24) ∨
          (E + 39 ≤ x ∧ x < E + 42)) (by vr_frame) fun x hx ↦ by unfold srcW37; omega))
        (fun x h1 h2 ↦ by unfold srcW37; omega))
      lay (valLt _) hroot hblk (by omega) (by omega) rp2 (by omega) jr2 (by omega) r02
      (sumLt _) D2Lt capLt (by vr_read) (by vr_read) (by vr_read) (by vr_read) (by vr_read)
      (by vr_read) (by vr_read) (by vr_read) (by vr_read) (by vr_read) (by vr_read)
      (fun t ht ↦ by vr_read (rd _ _ (by omega) (by unfold srcW37; omega) (rpC t ht)))
      (fun t ht ↦ by vr_read (rd _ _ (by omega) (by unfold srcW37; omega) (lrC t ht)))
      (fun x ↦ by
        have := x.2
        vr_read (rd _ _ (by omega) (by unfold srcW37; omega) (r0C x)))) ?_
    rintro c₂ m₃ ⟨hv, f₂, hc₂⟩
    have o1 : Holds m₃ (E + 1) (SRC + jj) := by
      rw [Holds, f₂.read (by omega) (by omega)]; vr_read h1
    have o2 : Holds m₃ (E + 2) (OUT + jj) := by
      rw [Holds, f₂.read (by omega) (by omega)]; vr_read h2
    have o0 : Holds m₃ E (j + 1) := by
      rw [Holds, f₂.read (by omega) (by omega)]; vr_read hcnt
    mstep storeWordDeref_spec (p := OUT + jj) (off := 0)
      (v := BitVec.ofNat w (outVal37 L (G := G) p cap top rep (src jj))) hv o2
    mstep addConstCell_spec (a := SRC + jj) (k := 1) (by vr_read o1)
    mstep addConstCell_spec (a := OUT + jj) (k := 1) (by vr_read o2)
    mlast subConstCell_spec (a := j + 1) (k := 1) (by vr_read o0)
    refine ⟨⟨by omega, by vr_val, by rw [hkj]; vr_val, by rw [hkj]; vr_val, ?_, ?_⟩, ?_⟩
    · refine f.trans (FrameOn.trans (FrameOn.trans
        (FrameOn.mono (W := fun x ↦ x = E + 13 ∨ (E + 16 ≤ x ∧ x < E + 24) ∨
          (E + 39 ≤ x ∧ x < E + 42)) (by vr_frame) fun x hx ↦ by unfold srcW37; omega)
        (f₂.mono fun x hx ↦ by unfold srcW37; omega))
        (FrameOn.mono (W := fun x ↦ x = OUT + jj ∨ (E ≤ x ∧ x < E + 3)) (by vr_frame)
          fun x hx ↦ by unfold srcW37; omega))
    · intro j' hj'
      by_cases e : j' = jj
      · subst e; vr_read
      · have d := done j' (by omega)
        have d2 : Holds m₃ (OUT + j') (outVal37 L (G := G) p cap top rep (src j')) := by
          rw [Holds, f₂.read (by omega) (by omega)]; vr_read d
        vr_read d2
    · clear * - hc₂
      generalize (∑ v ∈ range N, q v) = Q at hc₂ ⊢
      omega
  · exact ⟨le_rfl, cnt, by simpa using c1C, by simpa using c2C, FrameOn.refl _ _,
      fun j' hj' ↦ by omega⟩
  · rintro c m' ⟨⟨-, -, -, -, f, done⟩, hc⟩
    exact ⟨fun j hj ↦ done j (by omega), f, by omega⟩

end Source

@[expose] public def smOutEval37 (E : ℕ) : Stmt :=
  .seq (tree37Build (E + 16)) (.seq (dict37Driver (E + 39)) (srcLoop37 E))

public structure SmCells37 {w : ℕ} (m : Mem w) (E k SRC OUT N NR top RP JR R0 VR D2 cap TR S VB SB lo
    hi WB WS DB U R n : ℕ) : Prop where
  c0 : Holds m E k
  c1 : Holds m (E + 1) SRC
  c2 : Holds m (E + 2) OUT
  c3 : Holds m (E + 3) N
  c4 : Holds m (E + 4) NR
  c5 : Holds m (E + 5) top
  c6 : Holds m (E + 6) RP
  c7 : Holds m (E + 7) JR
  c8 : Holds m (E + 8) R0
  c9 : Holds m (E + 9) VR
  c10 : Holds m (E + 10) D2
  c11 : Holds m (E + 11) cap
  c12 : Holds m (E + 12) 0
  t10 : Holds m (E + 26) TR
  t11 : Holds m (E + 27) NR
  t12 : Holds m (E + 28) S
  t13 : Holds m (E + 29) VB
  t20 : Holds m (E + 36) SB
  t21 : Holds m (E + 37) lo
  t22 : Holds m (E + 38) hi
  d0 : Holds m (E + 39) N
  d1 : Holds m (E + 40) NR
  d2 : Holds m (E + 41) TR
  d3 : Holds m (E + 42) WB
  d4 : Holds m (E + 43) WS
  d5 : Holds m (E + 44) top
  d9 : Holds m (E + 48) n
  d10 : Holds m (E + 49) DB
  d11 : Holds m (E + 50) (WB + 4 * top + 6)
  d12 : Holds m (E + 51) R0
  d13 : Holds m (E + 52) D2
  d14 : Holds m (E + 53) RP
  d19 : Holds m (E + 58) 0
  d31 : Holds m (E + 70) top
  d32 : Holds m (E + 71) U
  d35 : Holds m (E + 74) R

section Fragment

variable {w n : ℕ} (L : StaticData74 n) {G : SimpleGraph (Fin n)} {Δ : ℕ}

public structure SmLay37 (w E k SRC OUT top RP R0 DB B SB VB S WB WS N n : ℕ) : Prop where
  rp : RP + top ≤ SB
  db : DB + B * n ≤ SB
  r0 : R0 + n ≤ SB
  sr1 : E + 106 ≤ SRC
  sr2 : SRC + k ≤ SB
  vb : WB + N * WS ≤ VB
  hS : top ≤ S
  out1 : VB + N * S ≤ OUT
  out2 : OUT + k < 2 ^ w

public theorem smOutEval37_spec (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count} {i0 : Fin L.B}
    (hi0 : i0 ∈ L.pieceBd p) (cap : ℕ)
    {E k SRC OUT top RP R0 DB SB VB S WB WS NR TR U R lo hi : ℕ} {rep src : ℕ → Fin n}
    {m : Mem w}
    (hlo : lo < hi) (hB : hi ≤ L.B) (hpb : ivl L.B lo hi = L.pieceBd p)
    (lay : DrvLay37 w (E + 39) (t37N lo hi) top U R WS WB NR TR DB R0 RP n L.B)
    (tlay : TreeLay37 w (E + 16) SB TR NR lo hi)
    (slay : SmLay37 w E k SRC OUT top RP R0 DB L.B SB VB S WB WS (t37N lo hi) n)
    (cells : SmCells37 m E k SRC OUT (t37N lo hi) NR top RP
      (WB + (t37N lo hi - 1) * WS + 4 * top + 6) R0 (VB + (t37N lo hi - 1) * S) (2 * Δ) cap
      TR S VB SB lo hi WB WS DB U R n)
    (zle : ∀ i : Fin L.B, lo ≤ (i : ℕ) → (i : ℕ) < hi → ∀ t, t < top →
      G.dist (L.bdAt i0) (rep t) ≤ G.dist (L.bdAt i) (rep t) + 2 * Δ)
    (r0Lt : ∀ t, t < top → G.dist (L.bdAt i0) (rep t) < 2 ^ w)
    (zU : ∀ i : Fin L.B, lo ≤ (i : ℕ) → (i : ℕ) < hi → ∀ t, t < top →
      L.classKey G Δ i0 i (rep t) < U)
    (valLt : ∀ s : Fin n, ∀ v, v < t37N lo hi → ∀ t, t < top →
      bdMinKey L G Δ i0 s (blk37 L.B lo hi v) (rep t) < 2 ^ w)
    (sumLt : ∀ s : Fin n, ∀ t, t < top →
      G.dist (L.bdAt i0) (rep t) + bdMinKey L G Δ i0 s (L.pieceBd p) (rep t) < 2 ^ w)
    (D2Lt : 2 * Δ < 2 ^ w) (capLt : cap < 2 ^ w)
    (srcC : ∀ j, j < k → Holds m (SRC + j) (src j : ℕ))
    (rpC : ∀ t, t < top → Holds m (RP + t) (rep t : ℕ))
    (dC : ∀ (i : Fin L.B) (x : Fin n), Holds m (DB + i * n + x) (G.dist (L.bdAt i) x))
    (r0C : ∀ x : Fin n, Holds m (R0 + x) (G.dist (L.bdAt i0) x)) :
    MemSpec (smOutEval37 E) m fun c m' ↦
      (∀ j, j < k → Holds m' (OUT + j) (outVal37 L (G := G) p cap top rep (src j))) ∧
      FrameOn (fun x ↦ tree37W (E + 16) SB TR NR lo hi x ∨
        drvW37 (E + 39) WB WS NR (t37N lo hi) x ∨ srcW37 E VB (t37N lo hi) S OUT k x) m m' ∧
      c ≤ (251 * t37N lo hi + 48) +
        (((20 * top + 23) * R + 434 * top + 364) * t37N lo hi + 3) +
        ((93 * treeClassSum L G Δ i0 ((range top).image rep) lo hi + 91 * t37N lo hi +
          109 * top + 86) * k + 3) := by
  have lay' := lay
  obtain ⟨rp1, rp2, db1, db2, r01, r02, tr1, tr2, nr, win, fits, kPos, topU, digits, room⟩ :=
    lay'
  obtain ⟨tlt, thi, tctrl, tstk, troom, tfits⟩ := tlay
  obtain ⟨sb1, sb2, sb3, sr1, sr2, vb1, hS, out1, out2⟩ := slay
  have hN := t37N_pos hlo
  have rt : WB + (t37N lo hi - 1) * WS + WS ≤ WB + t37N lo hi * WS :=
    stride37_le (show t37N lo hi - 1 < t37N lo hi by omega)
  have mn : DB + L.B * n ≤ SB := sb2
  unfold smOutEval37
  refine MemSpec.bind (tree37Build_spec (E := E + 16) ⟨tlt, thi, tctrl, tstk, troom, tfits⟩
    cells.t20 cells.t21 cells.t22 cells.t10 cells.t11 cells.t12 cells.t13) ?_
  rintro c₁ m₁ ⟨recs, f₁, hc₁⟩
  have rd₁ : ∀ x y, x < 2 ^ w → ¬ tree37W (E + 16) SB TR NR lo hi x → Holds m x y →
      Holds m₁ x y := fun x y hx h hy ↦ hy.frameOn f₁ hx h
  have env : DrvEnv37 L G Δ i0 m₁ (E + 39) lo hi top U R WS WB NR TR VB S DB R0 RP rep :=
    ⟨rd₁ _ _ (by omega) (by unfold tree37W; omega) cells.d4,
      rd₁ _ _ (by omega) (by unfold tree37W; omega) cells.d5,
      rd₁ _ _ (by omega) (by unfold tree37W; omega) cells.d9,
      rd₁ _ _ (by omega) (by unfold tree37W; omega) cells.d10,
      rd₁ _ _ (by omega) (by unfold tree37W; omega) cells.d11,
      rd₁ _ _ (by omega) (by unfold tree37W; omega) cells.d12,
      rd₁ _ _ (by omega) (by unfold tree37W; omega) cells.d13,
      rd₁ _ _ (by omega) (by unfold tree37W; omega) cells.d14,
      rd₁ _ _ (by omega) (by unfold tree37W; omega) cells.d19,
      rd₁ _ _ (by omega) (by unfold tree37W; omega) cells.d31,
      rd₁ _ _ (by omega) (by unfold tree37W; omega) cells.d32,
      rd₁ _ _ (by omega) (by unfold tree37W; omega) cells.d35, recs,
      fun t ht ↦ rd₁ _ _ (by omega) (by unfold tree37W; omega) (rpC t ht),
      fun i x ↦ by
        have := x.2
        have mi := Nat.mul_le_mul_right n (show (i : ℕ) + 1 ≤ L.B by omega)
        rw [add_mul, one_mul] at mi
        exact rd₁ _ _ (by omega) (by unfold tree37W; omega) (dC i x),
      fun x ↦ by
        have := x.2
        exact rd₁ _ _ (by omega) (by unfold tree37W; omega) (r0C x)⟩
  refine MemSpec.bind (dict37Driver_spec L G Δ i0 (E := E + 39) lay env hlo hB zle r0Lt zU
    (rd₁ _ _ (by omega) (by unfold tree37W; omega) cells.d0)
    (rd₁ _ _ (by omega) (by unfold tree37W; omega) cells.d1)
    (rd₁ _ _ (by omega) (by unfold tree37W; omega) cells.d2)
    (rd₁ _ _ (by omega) (by unfold tree37W; omega) cells.d3)) ?_
  rintro c₂ m₂ ⟨⟨q, lab, lv, rv, nodes⟩, f₂, hc₂⟩
  have rd₂ : ∀ x y, x < 2 ^ w → ¬ tree37W (E + 16) SB TR NR lo hi x →
      ¬ drvW37 (E + 39) WB WS NR (t37N lo hi) x → Holds m x y → Holds m₂ x y :=
    fun x y hx h1 h2 hy ↦ (rd₁ x y hx h1 hy).frameOn f₂ hx h2
  have recs₂ : ∀ v, v < t37N lo hi → T37Rec m₂ TR NR VB S lo hi v := fun v hv ↦
    T37Rec.of_drv (recs v hv) f₂ hv tr1 tr2 nr (by omega)
  have dC₂ : ∀ (i : Fin L.B) (x : Fin n), Holds m₂ (DB + i * n + x) (G.dist (L.bdAt i) x) :=
    fun i x ↦ by
      have := x.2
      have mi := Nat.mul_le_mul_right n (show (i : ℕ) + 1 ≤ L.B by omega)
      rw [add_mul, one_mul] at mi
      exact rd₂ _ _ (by omega) (by unfold tree37W; omega) (by unfold drvW37; omega) (dC i x)
  have hroot : blk37 L.B lo hi (t37N lo hi - 1) = L.pieceBd p := by
    unfold blk37; rw [t37Blk_root]; exact hpb
  have rr := nodes (t37N lo hi - 1) (by omega)
  refine MemSpec.mono (srcLoop37_spec L hc hclose hi0 cap (root := t37N lo hi - 1) (src := src)
    (E := E) (SRC := SRC) (OUT := OUT)
    (dnodes_treeDict L G Δ i0 hlo hB nodes)
    (fun s ↦ dnodes_evNodes L G Δ i0 s nodes recs₂ dC₂)
    (fun s ↦ dnodes_evLay L G Δ i0 s hlo hB nodes (by omega) nr (by omega) db2 win vb1
      (by omega) hS)
    valLt (by omega) hroot (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) out1 out2 sumLt D2Lt capLt
    (rd₂ _ _ (by omega) (by unfold tree37W; omega) (by unfold drvW37; omega) cells.c0)
    (rd₂ _ _ (by omega) (by unfold tree37W; omega) (by unfold drvW37; omega) cells.c1)
    (rd₂ _ _ (by omega) (by unfold tree37W; omega) (by unfold drvW37; omega) cells.c2)
    (rd₂ _ _ (by omega) (by unfold tree37W; omega) (by unfold drvW37; omega) cells.c3)
    (rd₂ _ _ (by omega) (by unfold tree37W; omega) (by unfold drvW37; omega) cells.c4)
    (rd₂ _ _ (by omega) (by unfold tree37W; omega) (by unfold drvW37; omega) cells.c5)
    (rd₂ _ _ (by omega) (by unfold tree37W; omega) (by unfold drvW37; omega) cells.c6)
    (rd₂ _ _ (by omega) (by unfold tree37W; omega) (by unfold drvW37; omega) cells.c7)
    (rd₂ _ _ (by omega) (by unfold tree37W; omega) (by unfold drvW37; omega) cells.c8)
    (rd₂ _ _ (by omega) (by unfold tree37W; omega) (by unfold drvW37; omega) cells.c9)
    (rd₂ _ _ (by omega) (by unfold tree37W; omega) (by unfold drvW37; omega) cells.c10)
    (rd₂ _ _ (by omega) (by unfold tree37W; omega) (by unfold drvW37; omega) cells.c11)
    (rd₂ _ _ (by omega) (by unfold tree37W; omega) (by unfold drvW37; omega) cells.c12)
    (fun j hj ↦ rd₂ _ _ (by omega) (by unfold tree37W; omega) (by unfold drvW37; omega)
      (srcC j hj))
    (fun t ht ↦ rd₂ _ _ (by omega) (by unfold tree37W; omega) (by unfold drvW37; omega)
      (rpC t ht))
    (fun t ht ↦ rr.labC t ht)
    (fun x ↦ by
      have := x.2
      exact rd₂ _ _ (by omega) (by unfold tree37W; omega) (by unfold drvW37; omega)
        (r0C x))) ?_
  rintro c₃ m₃ ⟨outs, f₃, hc₃⟩
  refine ⟨outs, ?_, ?_⟩
  · exact (f₁.mono fun x hx ↦ Or.inl hx).trans ((f₂.mono fun x hx ↦ Or.inr (Or.inl hx)).trans
      (f₃.mono fun x hx ↦ Or.inr (Or.inr hx)))
  · rw [tree37_sum_q L G Δ i0 hlo (fun v hv ↦ (nodes v hv).dict)] at hc₃
    clear * - hc₁ hc₂ hc₃
    generalize treeClassSum L G Δ i0 ((range top).image rep) lo hi = Q at hc₃ ⊢
    generalize ((20 * top + 23) * R + 434 * top + 364) * t37N lo hi = X at hc₂ ⊢
    generalize (93 * Q + 91 * t37N lo hi + 109 * top + 86) * k = Y at hc₃ ⊢
    omega

end Fragment

section Classifier

variable {n : ℕ}

@[expose] public def repNat37 {top : ℕ} (rep : Fin top → Fin n) (d : Fin n) (t : ℕ) : Fin n :=
  if h : t < top then rep ⟨t, h⟩ else d

public theorem repNat37_lt {top : ℕ} (rep : Fin top → Fin n) (d : Fin n) {t : ℕ} (h : t < top) :
    repNat37 rep d t = rep ⟨t, h⟩ := by
  simp [repNat37, h]

public theorem repNat37_image {top : ℕ} (rep : Fin top → Fin n) (d : Fin n) :
    (range top).image (repNat37 rep d) = univ.image rep := by
  ext x
  simp only [mem_image, mem_range, mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, (repNat37_lt rep d ht).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, c.2, repNat37_lt rep d c.2⟩

public theorem canonical_le_n (L : StaticData74 n) (G : SimpleGraph (Fin n)) (Δ : ℕ)
    (i0 : Fin L.B) (p : Fin L.count) :
    ((BeyondImp037SmallBridge.smOutside37 L p).image
      (projKey L G Δ i0 (L.pieceBd p))).card ≤ n :=
  card_image_le.trans ((card_le_univ _).trans (Fintype.card_fin n).le)

public theorem classifier_link37 {w W top : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m0 m : Mem w} (h : Static74 m0 ctx L) (p : Fin L.count) (i0 : Fin L.B)
    (hi0 : (i0 : ℕ) = L.pieceBdStart p) (rep : Fin top → Fin n) (d : Fin n)
    (repC : ∀ c : Fin top, Holds m (W + 8 * n + 9 + c) (rep c))
    (hcov : L.RepCover ctx.graph ctx.Δ p i0 (univ.image rep))
    (htop : top = ((BeyondImp037SmallBridge.smOutside37 L p).image
      (projKey L ctx.graph ctx.Δ i0 (L.pieceBd p))).card)
    {U : ℕ} (hU : 4 * ctx.Δ < U) :
    (∀ t, t < top → Holds m (W + 8 * n + 9 + t) (repNat37 rep d t : ℕ)) ∧
    (range top).image (repNat37 rep d) = univ.image rep ∧
    L.RepCover ctx.graph ctx.Δ p i0 ((range top).image (repNat37 rep d)) ∧
    L.pieceBdStart p < L.pieceBdStart p + L.pieceBdCount p ∧
    L.pieceBdStart p + L.pieceBdCount p ≤ L.B ∧ i0 ∈ L.pieceBd p ∧
    ivl L.B (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p) = L.pieceBd p ∧
    (∀ i : Fin L.B, L.pieceBdStart p ≤ (i : ℕ) →
      (i : ℕ) < L.pieceBdStart p + L.pieceBdCount p → ∀ t, t < top →
        ctx.graph.dist (L.bdAt i0) (repNat37 rep d t) ≤
          ctx.graph.dist (L.bdAt i) (repNat37 rep d t) + 2 * ctx.Δ) ∧
    (∀ i : Fin L.B, L.pieceBdStart p ≤ (i : ℕ) →
      (i : ℕ) < L.pieceBdStart p + L.pieceBdCount p → ∀ t, t < top →
        L.classKey ctx.graph ctx.Δ i0 i (repNat37 rep d t) < U) ∧
    (∀ s : Fin n, L.pieceOf s = p → ∀ c, n ≤ c →
      StaticData74.ecc ctx.graph s = max (outVal37 L (G := ctx.graph) p c top (repNat37 rep d) s)
        ((L.piece p).sup fun t ↦ min (L.inDist ctx.graph p s t) (L.viaBd ctx.graph p c s t))) ∧
    (top = 0 → ∀ c s, outVal37 L (G := ctx.graph) p c top (repNat37 rep d) s = 0) ∧
    treeClassSum L ctx.graph ctx.Δ i0 ((range top).image (repNat37 rep d)) (L.pieceBdStart p)
        (L.pieceBdStart p + L.pieceBdCount p) ≤
      treeClassSum L ctx.graph ctx.Δ i0 (BeyondImp037SmallBridge.smOutside37 L p)
        (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p) ∧
    top ≤ n := by
  obtain ⟨hc, hcl, hclose⟩ := h.small_hyps
  have v := h.valid
  have hM : 1 ≤ L.pieceBdCount p := by
    rw [L.pieceBdCount_eq]
    exact Finset.card_pos.mpr (L.pieceBd_nonempty v.rep_bd v.rep_mem p)
  have hiB := sc_bd_le L p
  have hi0m : i0 ∈ L.pieceBd p := (L.mem_pieceBd_iff v.bd_sorted).mpr ⟨by omega, by omega⟩
  have himg := repNat37_image rep d
  have hcov' : L.RepCover ctx.graph ctx.Δ p i0 ((range top).image (repNat37 rep d)) := by
    rw [himg]; exact hcov
  have memi : ∀ i : Fin L.B, L.pieceBdStart p ≤ (i : ℕ) →
      (i : ℕ) < L.pieceBdStart p + L.pieceBdCount p → i ∈ L.pieceBd p :=
    fun i h1 h2 ↦ (L.mem_pieceBd_iff v.bd_sorted).mpr ⟨h1, h2⟩
  refine ⟨fun t ht ↦ by rw [repNat37_lt rep d ht]; exact repC ⟨t, ht⟩, himg, hcov', by omega,
    hiB, hi0m, (pieceBd_eq_ivl L v.bd_sorted p).symm,
    fun i h1 h2 t _ ↦ L.bd_dist_le hc hclose (memi i h1 h2) hi0m _,
    fun i h1 h2 t _ ↦ lt_of_le_of_lt (L.classKey_le hc hclose hi0m (memi i h1 h2) _) hU,
    fun s hs c hcn ↦ ?_, fun h0 c s ↦ ?_, ?_, ?_⟩
  · rw [L.ecc_eq_smallEcc hc hcl hclose hcn hi0m hcov' hs]
    rfl
  · subst h0
    simp [outVal37]
  · exact BeyondImp037SmallBridge.treeClassSum_mono L _ _ _
      (by rw [himg]; exact BeyondImp037SmallBridge.subset_smOutside37_of_repCover L _ _ _ hcov) _ _
  · rw [htop]; exact canonical_le_n L _ _ _ p

public theorem smOutEval37_cost_canonical {c top b k ℓ R S Sp πp : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k)
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (htop : top ≤ n) (hR : R ≤ 6 * ℓ) (hS : S ≤ Sp) (hπ : top = πp)
    (hc : c ≤ (251 * (2 * b - 1) + 48) +
      (((20 * top + 23) * R + 434 * top + 364) * (2 * b - 1) + 3) +
      ((93 * S + 91 * (2 * b - 1) + 109 * top + 86) * k + 3)) :
    c ≤ smallPieceCost37 2700 k b n ℓ πp Sp := by
  subst hπ
  have h1 : (20 * top + 23) * R ≤ (20 * n + 23) * (6 * ℓ) := Nat.mul_le_mul (by omega) hR
  have e1 : (20 * n + 23) * (6 * ℓ) = 120 * (n * ℓ) + 138 * ℓ := by ring
  have h2 : 1 ≤ n * ℓ := Nat.mul_le_mul hn hℓ
  have h3 : ℓ ≤ n * ℓ := Nat.le_mul_of_pos_left ℓ hn
  have h4 : n ≤ n * ℓ := Nat.le_mul_of_pos_right n hℓ
  have inner : (20 * top + 23) * R + 434 * top + 364 ≤ 1056 * (n * ℓ) := by omega
  have drv : ((20 * top + 23) * R + 434 * top + 364) * (2 * b - 1) ≤
      1056 * (n * ℓ) * (2 * b) := Nat.mul_le_mul inner (by omega)
  have e2 : 1056 * (n * ℓ) * (2 * b) = 2112 * (b * n * ℓ) := by ring
  have bnl : b ≤ b * n * ℓ := by
    have := Nat.mul_le_mul_left b h2
    rw [Nat.mul_one, ← Nat.mul_assoc] at this
    exact this
  have hSk : S * k ≤ Sp * k := Nat.mul_le_mul_right k hS
  have bk : b * k ≤ k * b * k := by
    have := Nat.mul_le_mul_right (b * k) hk
    rw [Nat.one_mul] at this
    calc b * k ≤ k * (b * k) := this
      _ = k * b * k := by ring
  have kb : k ≤ b * k := Nat.le_mul_of_pos_left k hb
  have src : (93 * S + 91 * (2 * b - 1) + 109 * top + 86) * k ≤
      93 * (Sp * k) + 109 * (top * k) + 268 * (k * b * k) := by
    have e3 : (93 * S + 91 * (2 * b - 1) + 109 * top + 86) * k =
        93 * (S * k) + 91 * ((2 * b - 1) * k) + 109 * (top * k) + 86 * k := by ring
    have h5 : (2 * b - 1) * k ≤ 2 * (b * k) := by
      have := Nat.mul_le_mul_right k (show 2 * b - 1 ≤ 2 * b by omega)
      rw [Nat.mul_assoc] at this
      exact this
    rw [e3]
    omega
  unfold smallPieceCost37
  have e4 : 2700 * b * n * ℓ = 2700 * (b * n * ℓ) := by ring
  have e5 : 2700 * k * b * k = 2700 * (k * b * k) := by ring
  have e6 : 2700 * k * (Sp + top) = 2700 * (Sp * k) + 2700 * (top * k) := by ring
  rw [e4, e5, e6]
  omega

public theorem smOutEval37_classified {w W top E k SRC OUT R0 DB SB VB S WB WS NR TR U R cap : ℕ}
    {ctx : Section74Context n} {L : StaticData74 n} {m0 m : Mem w} (h : Static74 m0 ctx L)
    (p : Fin L.count) (i0 : Fin L.B) (hi0 : (i0 : ℕ) = L.pieceBdStart p)
    (rep : Fin top → Fin n) (d : Fin n) {src : ℕ → Fin n}
    (repC : ∀ c : Fin top, Holds m (W + 8 * n + 9 + c) (rep c))
    (hcov : L.RepCover ctx.graph ctx.Δ p i0 (univ.image rep))
    (htop : top = ((BeyondImp037SmallBridge.smOutside37 L p).image
      (projKey L ctx.graph ctx.Δ i0 (L.pieceBd p))).card)
    (hU : 4 * ctx.Δ < U) (hk : 1 ≤ k) (hR : R ≤ 6 * Nat.clog 2 (n + 2))
    (lay : DrvLay37 w (E + 39) (t37N (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p))
      top U R WS WB NR TR DB R0 (W + 8 * n + 9) n L.B)
    (tlay : TreeLay37 w (E + 16) SB TR NR (L.pieceBdStart p)
      (L.pieceBdStart p + L.pieceBdCount p))
    (slay : SmLay37 w E k SRC OUT top (W + 8 * n + 9) R0 DB L.B SB VB S WB WS
      (t37N (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p)) n)
    (cells : SmCells37 m E k SRC OUT
      (t37N (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p)) NR top (W + 8 * n + 9)
      (WB + (t37N (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p) - 1) * WS +
        4 * top + 6) R0
      (VB + (t37N (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p) - 1) * S)
      (2 * ctx.Δ) cap TR S VB SB (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p) WB WS
      DB U R n)
    (r0Lt : ∀ t, t < top → ctx.graph.dist (L.bdAt i0) (repNat37 rep d t) < 2 ^ w)
    (valLt : ∀ s : Fin n, ∀ v, v < t37N (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p) →
      ∀ t, t < top → bdMinKey L ctx.graph ctx.Δ i0 s
        (blk37 L.B (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p) v)
        (repNat37 rep d t) < 2 ^ w)
    (sumLt : ∀ s : Fin n, ∀ t, t < top → ctx.graph.dist (L.bdAt i0) (repNat37 rep d t) +
      bdMinKey L ctx.graph ctx.Δ i0 s (L.pieceBd p) (repNat37 rep d t) < 2 ^ w)
    (D2Lt : 2 * ctx.Δ < 2 ^ w) (capLt : cap < 2 ^ w) (hcap : n ≤ cap)
    (srcC : ∀ j, j < k → Holds m (SRC + j) (src j : ℕ))
    (dC : ∀ (i : Fin L.B) (x : Fin n), Holds m (DB + i * n + x) (ctx.graph.dist (L.bdAt i) x))
    (r0C : ∀ x : Fin n, Holds m (R0 + x) (ctx.graph.dist (L.bdAt i0) x)) :
    MemSpec (smOutEval37 E) m fun c m' ↦
      (∀ j, j < k →
        Holds m' (OUT + j) (outVal37 L (G := ctx.graph) p cap top (repNat37 rep d) (src j)) ∧
        (L.pieceOf (src j) = p → StaticData74.ecc ctx.graph (src j) =
          max (outVal37 L (G := ctx.graph) p cap top (repNat37 rep d) (src j))
            ((L.piece p).sup fun t ↦
              min (L.inDist ctx.graph p (src j) t) (L.viaBd ctx.graph p cap (src j) t)))) ∧
      FrameOn (fun x ↦ tree37W (E + 16) SB TR NR (L.pieceBdStart p)
          (L.pieceBdStart p + L.pieceBdCount p) x ∨
        drvW37 (E + 39) WB WS NR (t37N (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p)) x ∨
        srcW37 E VB (t37N (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p)) S OUT k x)
        m m' ∧
      c ≤ smallPieceCost37 2700 k (L.pieceBd p).card n (Nat.clog 2 (n + 2))
        ((BeyondImp037SmallBridge.smOutside37 L p).image
          (projKey L ctx.graph ctx.Δ i0 (L.pieceBd p))).card
        (treeClassSum L ctx.graph ctx.Δ i0 (BeyondImp037SmallBridge.smOutside37 L p)
          (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p)) := by
  obtain ⟨hc, -, hclose⟩ := h.small_hyps
  obtain ⟨rpC, -, -, hlo, hB, hi0m, hpb, zle, zU, sem, -, hsum, htn⟩ :=
    classifier_link37 h p i0 hi0 rep d repC hcov htop hU
  have hBn := h.sizes.2.1
  have hn : 1 ≤ n := by have := i0.2; omega
  refine MemSpec.mono (smOutEval37_spec L hc hclose hi0m cap hlo hB hpb lay tlay slay cells zle
    r0Lt zU valLt sumLt D2Lt capLt srcC rpC dC r0C) ?_
  rintro c m' ⟨outs, f, hcost⟩
  refine ⟨fun j hj ↦ ⟨outs j hj, fun hs ↦ sem _ hs cap hcap⟩, f, ?_⟩
  have hb : t37N (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p) =
      2 * (L.pieceBd p).card - 1 := by
    unfold t37N; rw [← L.pieceBdCount_eq]; omega
  rw [hb] at hcost
  have hℓ : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  have hb1 : 1 ≤ (L.pieceBd p).card := by rw [← L.pieceBdCount_eq]; omega
  exact smOutEval37_cost_canonical hb1 hk hn hℓ htn hR hsum htop hcost

end Classifier

end BeyondImp037SmallDriver

#print axioms BeyondImp037SmallDriver.dictSetup37_spec
#print axioms BeyondImp037SmallDriver.leafArm37_spec
#print axioms BeyondImp037SmallDriver.joinArm37_spec
#print axioms BeyondImp037SmallDriver.dictTail37_spec
#print axioms BeyondImp037SmallDriver.DNode37.of_frame
#print axioms BeyondImp037SmallDriver.DNode37.update
#print axioms BeyondImp037SmallDriver.stride37_le
#print axioms BeyondImp037SmallDriver.IsDict37.q_le
#print axioms BeyondImp037SmallDriver.row37_val
#print axioms BeyondImp037SmallDriver.dictArm37_spec
#print axioms BeyondImp037SmallDriver.DNode37.of_arm
#print axioms BeyondImp037SmallDriver.dictBody37_step
#print axioms BeyondImp037SmallDriver.dict37Driver_spec
#print axioms BeyondImp037SmallDriver.T37Rec.of_drv
#print axioms BeyondImp037SmallDriver.dnodes_treeDict
#print axioms BeyondImp037SmallDriver.dnodes_evNodes
#print axioms BeyondImp037SmallDriver.dnodes_evLay
#print axioms BeyondImp037SmallDriver.t37Blk_root
#print axioms BeyondImp037SmallDriver.t37N_pos
#print axioms BeyondImp037SmallDriver.EvNodes37.of_frame
#print axioms BeyondImp037SmallDriver.srcLoop37_spec
#print axioms BeyondImp037SmallDriver.smOutEval37_spec
#print axioms BeyondImp037SmallDriver.repNat37_lt
#print axioms BeyondImp037SmallDriver.repNat37_image
#print axioms BeyondImp037SmallDriver.canonical_le_n
#print axioms BeyondImp037SmallDriver.classifier_link37
#print axioms BeyondImp037SmallDriver.smOutEval37_cost_canonical
#print axioms BeyondImp037SmallDriver.smOutEval37_classified
