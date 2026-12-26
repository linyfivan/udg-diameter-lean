module

public import Imp13LayoutAudit
public import Imp13StageAudit
public import Imp12IfaceAudit
public import Imp12OrderRamAudit
public import Imp12ConvInvRamAudit
public import Global74RoundDriverAudit
public import Rounds74LoopAudit

namespace ImproveAudit

open Finset BaselineAudit UDG.Ram

section Orders

variable {n : ℕ}

public abbrev K31 (ctx : Section74Context n) : ℕ := 2 * ctx.σ * ctx.rounds + 1

public abbrev D31 (n : ℕ) : ℕ := lay31D n

public abbrev S31 (n : ℕ) : ℕ := lay31S n

public abbrev Draws31 (ctx : Section74Context n) : Type :=
  Fin (K31 ctx * D31 n) → Fin (S31 n) → Fin (6 * n)

public theorem rounds31_pos (ctx : Section74Context n) : 0 < ctx.rounds := by
  unfold Section74Context.rounds; omega

public inductive GOrd (rounds σ : ℕ) where
  | init
  | search (j : Fin rounds) (t : Fin σ)
  | aux (j : Fin rounds) (t : Fin σ)
  deriving DecidableEq, Fintype

namespace GOrd

variable {rounds σ : ℕ}

@[expose] public def view : GOrd rounds σ → RoundPathView
  | init => .previousFull
  | search _ t => .search (t.val + 1)
  | aux _ t => .auxiliary (t.val + 1)

@[expose] public def radius (ctx : Section74Context n) : GOrd rounds σ → ℤ
  | init => ctx.radius 0
  | search j _ => ctx.radius j
  | aux j _ => ctx.radius j

@[expose] public def round (h : 0 < rounds) : GOrd rounds σ → Fin rounds
  | init => ⟨0, h⟩
  | search j _ => j
  | aux j _ => j

public theorem slot_lt {j t : ℕ} (hj : j < rounds) (ht : t < 2 * σ) :
    1 + 2 * σ * j + t < 2 * σ * rounds + 1 := by
  have : 2 * σ * (j + 1) ≤ 2 * σ * rounds := Nat.mul_le_mul_left _ hj
  nlinarith

@[expose] public def slot : GOrd rounds σ → Fin (2 * σ * rounds + 1)
  | init => ⟨0, by omega⟩
  | search j t => ⟨1 + 2 * σ * j + t, slot_lt j.isLt (by omega)⟩
  | aux j t => ⟨1 + 2 * σ * j + (σ + t), slot_lt j.isLt (by omega)⟩

private theorem slot_cancel {a b c d B : ℕ} (hb : b < B) (hd : d < B)
    (h : B * a + b = B * c + d) : a = c ∧ b = d := by
  rcases Nat.lt_trichotomy a c with hac | hac | hac
  · exfalso
    have : B * (a + 1) ≤ B * c := Nat.mul_le_mul_left _ hac
    nlinarith
  · subst hac; omega
  · exfalso
    have : B * (c + 1) ≤ B * a := Nat.mul_le_mul_left _ hac
    nlinarith

public theorem slot_injective : Function.Injective (slot : GOrd rounds σ → _) := by
  intro x y h
  have hv := congrArg Fin.val h
  cases x <;> cases y <;> simp only [slot] at hv
  · rfl
  · omega
  · omega
  · omega
  · rename_i j t j' t'
    obtain ⟨e1, e2⟩ := slot_cancel (B := 2 * σ) (by omega) (by omega)
      (show 2 * σ * j.val + t.val = 2 * σ * j'.val + t'.val by omega)
    rw [Fin.ext e1, Fin.ext e2]
  · rename_i j t j' t'
    obtain ⟨_, e2⟩ := slot_cancel (B := 2 * σ) (by omega) (by omega)
      (show 2 * σ * j.val + t.val = 2 * σ * j'.val + (σ + t'.val) by omega)
    omega
  · omega
  · rename_i j t j' t'
    obtain ⟨_, e2⟩ := slot_cancel (B := 2 * σ) (by omega) (by omega)
      (show 2 * σ * j.val + (σ + t.val) = 2 * σ * j'.val + t'.val by omega)
    omega
  · rename_i j t j' t'
    obtain ⟨e1, e2⟩ := slot_cancel (B := 2 * σ) (by omega) (by omega)
      (show 2 * σ * j.val + (σ + t.val) = 2 * σ * j'.val + (σ + t'.val) by omega)
    rw [Fin.ext e1, Fin.ext (by omega : t.val = t'.val)]

public theorem viewRows_pos (hn : 1 ≤ n) (hσ : 0 < σ) (o : GOrd rounds σ) :
    0 < (viewRows (roundTag σ n) o.view).card := by
  cases o with
  | init =>
    have h := RoundOrder.viewRows_pos (n := n) hn hσ 0 (RoundOrder.prev : RoundOrder σ)
    simpa [RoundOrder.view, GOrd.view] using h
  | search j t =>
    exact RoundOrder.viewRows_pos (n := n) hn hσ 0 (RoundOrder.search t)
  | aux j t =>
    exact RoundOrder.viewRows_pos (n := n) hn hσ 0 (RoundOrder.aux t)

end GOrd

@[expose] public def gordRow31 (ctx : Section74Context n) (o : GOrd ctx.rounds ctx.σ)
    (i : Fin (D31 n)) : Fin (K31 ctx * D31 n) :=
  finProdFinEquiv (o.slot, i)

@[expose] public noncomputable def machOrder31 (ctx : Section74Context n) (hn : 0 < n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (v : RoundPathView) (r : ℤ)
    (jr : Fin ctx.rounds) (hv : 0 < (viewRows (roundTag ctx.σ n) v).card)
    (U : Fin (D31 n) → Fin (S31 n) → Fin (6 * n)) : List (Fin n) :=
  omViewOrder ctx.point ctx.kind r ctx.σ v (ordChoices (⟨0, hn⟩ : Fin n)) (fun _ ↦ ⟨0, hv⟩) jr raw
    (fun i s ↦ omModFin hv (U i s))

public theorem machOrder31_congr (ctx : Section74Context n) (hn : 0 < n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) {v v' : RoundPathView} {r r' : ℤ}
    {jr jr' : Fin ctx.rounds} (hv : v = v') (hr : r = r') (hj : jr = jr')
    (p : 0 < (viewRows (roundTag ctx.σ n) v).card) (p' : 0 < (viewRows (roundTag ctx.σ n) v').card)
    (U : Fin (D31 n) → Fin (S31 n) → Fin (6 * n)) :
    machOrder31 ctx hn raw v r jr p U = machOrder31 ctx hn raw v' r' jr' p' U := by
  subst hv hr hj
  rfl

@[expose] public noncomputable def gord31 (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (o : GOrd ctx.rounds ctx.σ) : List (Fin n) :=
  if hn : 0 < n then
    machOrder31 ctx hn raw o.view (o.radius ctx) (o.round (rounds31_pos ctx))
      (GOrd.viewRows_pos hn ctx.sigmaPos o) (fun i s ↦ u (gordRow31 ctx o i) s)
  else []

public theorem gord31_perm (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (o : GOrd ctx.rounds ctx.σ) :
    (gord31 ctx raw u o).Nodup ∧ (gord31 ctx raw u o).length = n := by
  unfold gord31
  split_ifs with hn
  · unfold machOrder31 omViewOrder
    obtain ⟨hnd, hfin⟩ := finalOrder_perm (ordChoices (⟨0, hn⟩ : Fin n))
      (omViewRow ctx.point ctx.kind (o.radius ctx) ctx.σ o.view) 25 8
      (fun k ↦ raw (roundTableIndex (o.round (rounds31_pos ctx)) (omViewIdx ctx.σ n o.view k)))
      (extTape (fun _ ↦ ⟨0, GOrd.viewRows_pos hn ctx.sigmaPos o⟩)
        (fun i s ↦ omModFin (GOrd.viewRows_pos hn ctx.sigmaPos o) (u (gordRow31 ctx o i) s)))
      univ
    refine ⟨hnd, ?_⟩
    have := List.toFinset_card_of_nodup hnd
    rw [hfin, card_univ, Fintype.card_fin] at this
    exact this.symm
  · have : n = 0 := by omega
    subst this
    exact ⟨List.nodup_nil, rfl⟩

@[expose] public noncomputable def gordOrder31 (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (o : GOrd ctx.rounds ctx.σ) : Fin n ≃ Fin n :=
  listOrder (gord31 ctx raw u o) (gord31_perm ctx raw u o).1 (gord31_perm ctx raw u o).2

public theorem map_gordOrder31 (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (o : GOrd ctx.rounds ctx.σ) :
    (List.finRange n).map (gordOrder31 ctx raw u o).symm = gord31 ctx raw u o :=
  map_listOrder _ _ _

end Orders

section RoundOrders

variable {n : ℕ}

@[expose] public def roundSlot31 (ctx : Section74Context n) (j : Fin ctx.rounds) :
    RoundOrder ctx.σ → GOrd ctx.rounds ctx.σ
  | .prev => if (j : ℕ) = 0 then .init
      else .aux ⟨(j : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ (lastType ctx)
  | .search t => .search j t
  | .aux t => .aux j t

public theorem roundSlot31_injective (ctx : Section74Context n) (j : Fin ctx.rounds) :
    Function.Injective (roundSlot31 ctx j) := by
  intro x y h
  cases x <;> cases y <;> simp only [roundSlot31] at h
  · rfl
  · split_ifs at h
  · split_ifs at h with h0
    simp only [GOrd.aux.injEq] at h
    exact absurd (congrArg Fin.val h.1) (by simp only; omega)
  · split_ifs at h
  · simp only [GOrd.search.injEq] at h; rw [h.2]
  · cases h
  · split_ifs at h with h0
    simp only [GOrd.aux.injEq] at h
    exact absurd (congrArg Fin.val h.1) (by simp only; omega)
  · cases h
  · simp only [GOrd.aux.injEq] at h; rw [h.2]

public theorem roundRow31_injective (ctx : Section74Context n) (j : Fin ctx.rounds) :
    Function.Injective (stg31Row (D := D31 n) fun o : RoundOrder ctx.σ ↦ (roundSlot31 ctx j o).slot) :=
  stg31Row_injective (GOrd.slot_injective.comp (roundSlot31_injective ctx j))

@[expose] public noncomputable def roundSeed31 (ctx : Section74Context n) (hn : 0 < n)
    (j : Fin ctx.rounds) : (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j (fun _ ↦ S31 n) o :=
  fun o _ ↦ omViewPerm ctx.σ n (o.view j) ⟨0, RoundOrder.viewRows_pos hn ctx.sigmaPos j o⟩

@[expose] public noncomputable def roundTape31 (ctx : Section74Context n) (hn : 0 < n)
    (u : Draws31 ctx) (j : Fin ctx.rounds) :
    RoundTape ctx.σ n j (fun _ ↦ S31 n) (fun _ ↦ D31 n) :=
  fun o i s ↦ omViewPerm ctx.σ n (o.view j)
    (stg31RoundTape hn ctx.sigmaPos j
      (stg31Row fun o : RoundOrder ctx.σ ↦ (roundSlot31 ctx j o).slot) u o i s)

public theorem ledgerOrder_roundTape31 (ctx : Section74Context n) (hn : 0 < n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (o : RoundOrder ctx.σ) :
    ledgerOrder ctx (ordChoices (⟨0, hn⟩ : Fin n)) j (fun _ ↦ S31 n) (fun _ ↦ D31 n)
        (roundSeed31 ctx hn j) raw o (roundTape31 ctx hn u j o) =
      gord31 ctx raw u (roundSlot31 ctx j o) := by
  have pos := RoundOrder.viewRows_pos hn ctx.sigmaPos j o
  have step : ledgerOrder ctx (ordChoices (⟨0, hn⟩ : Fin n)) j (fun _ ↦ S31 n) (fun _ ↦ D31 n)
      (roundSeed31 ctx hn j) raw o (roundTape31 ctx hn u j o) =
      machOrder31 ctx hn raw (o.view j) (o.radius ctx j) (o.round j) pos
        (fun i s ↦ u (gordRow31 ctx (roundSlot31 ctx j o) i) s) := by
    unfold ledgerOrder machOrder31
    exact (omViewOrder_eq _ _ _ _ _ _ _ _ _ _).symm
  rw [step]
  unfold gord31
  simp only [hn, ↓reduceDIte]
  have hσ := ctx.sigmaPos
  apply machOrder31_congr
  · cases o with
    | prev =>
      by_cases h0 : (j : ℕ) = 0
      · simp [RoundOrder.view, roundSlot31, h0, GOrd.view]
      · simp only [RoundOrder.view, roundSlot31, h0, ↓reduceIte, GOrd.view, lastType]
        congr 1
        omega
    | search t => rfl
    | aux t => rfl
  · cases o with
    | prev =>
      by_cases h0 : (j : ℕ) = 0
      · simp [RoundOrder.radius, roundSlot31, h0, GOrd.radius]
      · simp [RoundOrder.radius, roundSlot31, h0, GOrd.radius]
    | search t => rfl
    | aux t => rfl
  · cases o with
    | prev =>
      by_cases h0 : (j : ℕ) = 0
      · apply Fin.ext
        simp [RoundOrder.round, roundSlot31, h0, GOrd.round]
      · apply Fin.ext
        simp [RoundOrder.round, roundSlot31, h0, GOrd.round]
    | search t => rfl
    | aux t => rfl

public theorem uavg_roundTape31 (ctx : Section74Context n) (hn : 0 < n) (j : Fin ctx.rounds)
    (f : RoundTape ctx.σ n j (fun _ ↦ S31 n) (fun _ ↦ D31 n) → ℝ) :
    uavg (fun u : Draws31 ctx ↦ f (roundTape31 ctx hn u j)) = uavg f := by
  let E : RoundTape ctx.σ n j (fun _ ↦ S31 n) (fun _ ↦ D31 n) ≃
      RoundTape ctx.σ n j (fun _ ↦ S31 n) (fun _ ↦ D31 n) :=
    Equiv.piCongrRight fun o ↦ Equiv.piCongrRight fun _ ↦ Equiv.piCongrRight fun _ ↦
      omViewPerm ctx.σ n (o.view j)
  have h1 : (fun u : Draws31 ctx ↦ f (roundTape31 ctx hn u j)) =
      fun u ↦ (fun x ↦ f (E x)) (stg31RoundTape hn ctx.sigmaPos j
        (stg31Row fun o : RoundOrder ctx.σ ↦ (roundSlot31 ctx j o).slot) u) := rfl
  rw [h1, stg31_uavg_roundTape hn ctx.sigmaPos (j : ℕ) _ (roundRow31_injective ctx j)
    (fun x ↦ f (E x)), uavg_equiv E f]

end RoundOrders

section State

variable {n : ℕ}

@[expose] public def DrawsAt31 (ctx : Section74Context n) (u : Draws31 ctx)
    (m : Mem (wordWidth 96 n)) : Prop :=
  lay31Draws n + K31 ctx * D31 n * S31 n ≤ segBase n 28 ∧
    ∀ (r : Fin (K31 ctx * D31 n)) (s : Fin (S31 n)),
      Holds m (lay31Draws n + (finProdFinEquiv (r, s) : ℕ)) (u r s)

public theorem drawsAt31_cap (ctx : Section74Context n) (hσ : ctx.σ = 36) (hΔ : ctx.Δ ≤ n) :
    lay31Draws n + K31 ctx * D31 n * S31 n ≤ segBase n 28 := by
  have hK : K31 ctx ≤ 433 * (n + 2) := by
    unfold K31 Section74Context.rounds
    rw [hσ]; omega
  have hD : D31 n ≤ n + 2 := by have := lay31_clog_le n; unfold D31 lay31D; omega
  have hS : S31 n ≤ n + 2 := by have := lay31_shrinkS_le n; unfold S31 lay31S; omega
  have b : K31 ctx * D31 n * S31 n ≤ 433 * (n + 2) * (n + 2) * (n + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul hK hD) hS
  have c := lay31_cubic_le_seg n
  have e : 433 * (n + 2) * (n + 2) * (n + 2) = 433 * (n + 2) ^ 3 := by ring
  have p : 0 < (n + 2) ^ 3 := by positivity
  unfold lay31Draws segBase
  omega

public theorem smpReadTable_drawsAt31 (ctx : Section74Context n) (u : Draws31 ctx)
    {m : Mem (wordWidth 96 n)} (h : DrawsAt31 ctx u m) (z : Fin (6 * n)) :
    smpReadTable m (lay31Draws n) (K31 ctx * D31 n) (S31 n) z = u := by
  funext r s
  have fit : 6 * n < 2 ^ wordWidth 96 n := (dir31_values_fit n).2.2.2.2.2.2.2.1
  unfold smpReadTable
  rw [h.2 r s]
  have hlt : (u r s : ℕ) < 2 ^ wordWidth 96 n := lt_trans (u r s).isLt fit
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Fin.is_lt, ↓reduceDIte]

public theorem drawsAt31_of_smpArray (ctx : Section74Context n) {m : Mem (wordWidth 96 n)}
    {l : List (Fin (6 * n))} (hcap : lay31Draws n + K31 ctx * D31 n * S31 n ≤ segBase n 28)
    (harr : SmpArray m (lay31Draws n) l) (hlen : l.length = K31 ctx * D31 n * S31 n)
    (z : Fin (6 * n)) :
    DrawsAt31 ctx (smpReadTable m (lay31Draws n) (K31 ctx * D31 n) (S31 n) z) m := by
  refine ⟨hcap, fun r s ↦ ?_⟩
  have fit : 6 * n < 2 ^ wordWidth 96 n := (dir31_values_fit n).2.2.2.2.2.2.2.1
  have hq : (finProdFinEquiv (r, s) : ℕ) < l.length := by
    rw [hlen]; exact (finProdFinEquiv (r, s)).isLt
  have hlt : (l[(finProdFinEquiv (r, s) : ℕ)] : ℕ) < 2 ^ wordWidth 96 n :=
    lt_trans (l[(finProdFinEquiv (r, s) : ℕ)]).isLt fit
  have hv : ((smpReadTable m (lay31Draws n) (K31 ctx * D31 n) (S31 n) z r s : Fin (6 * n)) : ℕ) =
      (l[(finProdFinEquiv (r, s) : ℕ)] : ℕ) := by
    unfold smpReadTable
    rw [harr _ hq]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Fin.is_lt, ↓reduceDIte]
  show m _ = some (.word (BitVec.ofNat _ _))
  rw [hv]
  exact harr _ hq

@[expose] public def ordSlot31 (σ : ℕ) : RoundOrder σ → ℕ
  | .prev => 0
  | .search t => 1 + t
  | .aux t => 1 + σ + t

public theorem ordSlot31_le {σ : ℕ} (hσ : σ ≤ 36) (o : RoundOrder σ) : ordSlot31 σ o ≤ 72 := by
  cases o <;> simp only [ordSlot31] <;> omega

public theorem ordSlot31_injective (σ : ℕ) : Function.Injective (ordSlot31 σ) := by
  intro x y h
  cases x <;> cases y <;> simp only [ordSlot31] at h
  all_goals first
    | rfl
    | omega
    | (rename_i a b; rw [Fin.ext (by omega : a.val = b.val)])

@[expose] public def OrderWords31 (m : Mem (wordWidth 96 n)) (B : ℕ) (ord : Fin n ≃ Fin n) :
    Prop :=
  (∀ r : Fin n, Holds m (B + (r : ℕ)) (ord.symm r : ℕ)) ∧
    ∀ x : Fin n, Holds m (B + n + (x : ℕ)) (ord x : ℕ)

@[expose] public def OrdersReady31 (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx) (j : Fin ctx.rounds)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∀ o : RoundOrder ctx.σ,
    OrderWords31 m (lay31OrdSlot n (ordSlot31 ctx.σ o)) (gordOrder31 ctx raw u (roundSlot31 ctx j o))

@[expose] public noncomputable def rep31 (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (f : RoundRowFamily) : Fin n → Fin n :=
  if hn : 0 < n then
    roundRep ctx.point ctx.kind (ctx.radius j) ctx.σ f (ordChoices (⟨0, hn⟩ : Fin n)) j raw
  else id

@[expose] public noncomputable def repList31 (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (f : RoundRowFamily) : List (Fin n) :=
  (univ.image (rep31 ctx raw j f)).sort (· ≤ ·)

@[expose] public noncomputable def repQ31 (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (f : RoundRowFamily) : ℕ :=
  (univ.image (rep31 ctx raw j f)).card

public theorem repList31_length (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (f : RoundRowFamily) : (repList31 ctx raw j f).length = repQ31 ctx raw j f :=
  Finset.length_sort _

@[expose] public noncomputable def repId31 (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (f : RoundRowFamily) (x : Fin n) : ℕ :=
  (repList31 ctx raw j f).idxOf (rep31 ctx raw j f x)

public theorem repId31_lt (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (f : RoundRowFamily) (x : Fin n) : repId31 ctx raw j f x < repQ31 ctx raw j f := by
  rw [← repList31_length]
  apply List.idxOf_lt_length_of_mem
  rw [repList31, Finset.mem_sort]
  exact mem_image_of_mem _ (mem_univ x)

@[expose] public def famIdx31 (σ : ℕ) : RoundRowFamily → ℕ
  | .previousFull => 0
  | .typed t => t
  | .cumulative t => σ + 1 + t

public theorem famIdx31_lt {σ : ℕ} (leg : RoundLeg σ) : famIdx31 σ leg.family < 2 * σ + 1 := by
  cases leg <;> simp only [RoundLeg.family, famIdx31] <;> omega

public theorem famIdx31_inj {σ : ℕ} {a b : RoundLeg σ}
    (h : famIdx31 σ a.family = famIdx31 σ b.family) : a.family = b.family := by
  cases a <;> cases b <;> simp only [RoundLeg.family, famIdx31] at h ⊢
  all_goals first | omega | (congr 1; try omega)

@[expose] public def repIdBase31 (n f : ℕ) : ℕ := lay31RepIdArr n + f * (2 * n + 1)

@[expose] public def repTabBase31 (n f : ℕ) : ℕ := lay31RepTable n n f

@[expose] public def RepWords31 (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (f : RoundRowFamily) (I B : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  (∀ x : Fin n, Holds m (I + (x : ℕ)) (repId31 ctx raw j f x)) ∧
  (∀ a : Fin (repQ31 ctx raw j f), Holds m (I + n + (a : ℕ))
    ((repList31 ctx raw j f)[(a : ℕ)]'(by rw [repList31_length]; exact a.isLt) : ℕ)) ∧
  Holds m (I + 2 * n) (repQ31 ctx raw j f) ∧
  ∀ (a : Fin (repQ31 ctx raw j f)) (s : Fin n), Holds m (B + (a : ℕ) * n + (s : ℕ))
    (if roundBallBit ctx.graph ctx.kind (ctx.radius j) f s
        ((repList31 ctx raw j f)[(a : ℕ)]'(by rw [repList31_length]; exact a.isLt)) then 1 else 0)

@[expose] public def RepReady31 (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∀ leg : RoundLeg ctx.σ, leg.source ctx ≠ none → RepWords31 ctx raw j leg.family
    (repIdBase31 n (famIdx31 ctx.σ leg.family)) (repTabBase31 n (famIdx31 ctx.σ leg.family)) m

public structure RoundState31 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (ans : ℕ) (m : Mem (wordWidth 96 n)) : Prop where
  static : Static74 m ctx L
  ready : Ready n ctx m
  bits : View74TableBits ctx raw m
  dir : Dir31Extra m n
  draws : DrawsAt31 ctx u m

  posClean : CleanWords (lay31Pos n) n n m
  answer : Holds m dir74Ans ans
  prev : 0 < (j : ℕ) → OrderWords31 m (lay31Prev n) (gordOrder31 ctx raw u (roundSlot31 ctx j .prev))
  persist : 0 < (j : ℕ) → BankRows74 ctx L m (bank74 j)
    (gordOrder31 ctx raw u (roundSlot31 ctx j .prev)) (fun p v ↦ clipRow74 ctx L j p .previousFull v)

@[expose] public def RoundCore31 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (ord : Fin n ≃ Fin n) (j : ℕ)
    (ans : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  Static74 m ctx L ∧ Ready n ctx m ∧ View74TableBits ctx raw m ∧ Holds m dir74Ans ans ∧
    (0 < j → BankRows74 ctx L m (bank74 j) ord (fun p v ↦ clipRow74 ctx L j p .previousFull v))

public theorem roundState74_iff_core
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) (ans : ℕ)
    (m : Mem (wordWidth 96 n)) :
    RoundState74 Ready ctx L raw j ans m ↔
      RoundCore31 Ready ctx L raw (viewOrder74 ctx j raw .previousFull) j ans m :=
  ⟨fun h ↦ ⟨h.static, h.ready, h.bits, h.answer, h.persist⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

public theorem roundState31_iff_core
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (ans : ℕ) (m : Mem (wordWidth 96 n)) :
    RoundState31 Ready ctx L raw u j ans m ↔
      RoundCore31 Ready ctx L raw (gordOrder31 ctx raw u (roundSlot31 ctx j .prev)) j ans m ∧
        Dir31Extra m n ∧ DrawsAt31 ctx u m ∧ CleanWords (lay31Pos n) n n m ∧
        (0 < (j : ℕ) →
          OrderWords31 m (lay31Prev n) (gordOrder31 ctx raw u (roundSlot31 ctx j .prev))) :=
  ⟨fun h ↦ ⟨⟨h.static, h.ready, h.bits, h.answer, h.persist⟩, h.dir, h.draws, h.posClean, h.prev⟩,
    fun h ↦ ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2.1, h.2.2.1, h.2.2.2.1, h.1.2.2.2.1, h.2.2.2.2,
      h.1.2.2.2.2⟩⟩

@[expose] public def RunsOk31 (ord : Fin n ≃ Fin n) (ground : Finset (Fin n)) (X : Set (Fin n))
    (row : List (ℕ × ℕ)) : Prop :=
  CanonicalRuns row ∧ (∀ x ∈ row, x.2 ≤ ground.card) ∧ LocalRuns ord ground X row

end State

section Costs

variable {n : ℕ}

public abbrev lg31 (n : ℕ) : ℕ := Nat.clog 2 (n + 2)

@[expose] public noncomputable def legSrc31 (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) : List (Fin n) :=
  match leg.source ctx with
  | none => []
  | some o => gord31 ctx raw u (roundSlot31 ctx j o)

@[expose] public noncomputable def legTgt31 (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) : List (Fin n) :=
  gord31 ctx raw u (roundSlot31 ctx j (leg.target ctx))

@[expose] public noncomputable def legPieceCost31 (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) (P : Fin L.count) : ℕ :=
  legPieceCost (pieceGround74 ctx L P) (leg.rows ctx L P)
    (unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ) (repQ31 ctx raw j leg.family)
    (legSrc31 ctx raw u j leg) (legTgt31 ctx raw u j leg)
    (pieceExc (leg.rows ctx L P) (unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ)
      (rep31 ctx raw j leg.family) (pieceGround74 ctx L P))

@[expose] public noncomputable def legCost31 (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) : ℕ :=
  ∑ P ∈ largePieces74 ctx L, legPieceCost31 ctx L raw u j leg P +
    if leg = .step13 then insertWork ctx L j else 0

public theorem legCost31_eq_ledger (ctx : Section74Context n) (L : StaticData74 n) (hn : 0 < n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) :
    legCost31 ctx L raw u j leg =
      leg.cost ctx L (ordChoices (⟨0, hn⟩ : Fin n)) j (fun _ ↦ S31 n) (fun _ ↦ D31 n)
        (roundSeed31 ctx hn j) raw (roundTape31 ctx hn u j) := by
  have hs : leg.sourceList ctx (ordChoices (⟨0, hn⟩ : Fin n)) j (fun _ ↦ S31 n) (fun _ ↦ D31 n)
      (roundSeed31 ctx hn j) raw (roundTape31 ctx hn u j) = legSrc31 ctx raw u j leg := by
    unfold RoundLeg.sourceList legSrc31
    cases leg.source ctx with
    | none => rfl
    | some o => exact ledgerOrder_roundTape31 ctx hn raw u j o
  have ht : leg.targetList ctx (ordChoices (⟨0, hn⟩ : Fin n)) j (fun _ ↦ S31 n) (fun _ ↦ D31 n)
      (roundSeed31 ctx hn j) raw (roundTape31 ctx hn u j) = legTgt31 ctx raw u j leg :=
    ledgerOrder_roundTape31 ctx hn raw u j _
  have hr : rep31 ctx raw j leg.family = roundRep ctx.point ctx.kind (ctx.radius j) ctx.σ
      leg.family (ordChoices (⟨0, hn⟩ : Fin n)) j raw := by
    unfold rep31
    simp only [hn, ↓reduceDIte]
  unfold RoundLeg.cost convCost legCost31 legPieceCost31 repQ31
  rw [hs, ht, hr]

@[expose] public noncomputable def conv31Charge (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) (P : Fin L.count) : ℕ :=
  cg * (lg31 n + 1) * (legPieceCost31 ctx L raw u j leg P + n + 1)

@[expose] public def gordZ31 (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (o : GOrd ctx.rounds ctx.σ) : ℕ :=
  ((viewRows (roundTag ctx.σ n) o.view).filter
    fun i ↦ raw (roundTableIndex (o.round (rounds31_pos ctx)) i) = true).card

@[expose] public def famZ31 (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (f : RoundRowFamily) : ℕ :=
  ((famRows ctx.σ n f).filter fun i ↦ raw (roundTableIndex j i) = true).card

@[expose] public def ordCharge31 (T : ℕ → ℕ) (cg n Z : ℕ) : ℕ :=
  cg * (lg31 n + 1) * ((Z + 1) * (T n + n + 1))

@[expose] public def repCharge31 (T : ℕ → ℕ) (cg n Zf q : ℕ) : ℕ :=
  cg * (lg31 n + 1) * ((Zf + q + 1) * (T n + n + 1))

@[expose] public def roundFams31 (ctx : Section74Context n) : Finset RoundRowFamily :=
  ((univ : Finset (RoundLeg ctx.σ)).filter fun leg ↦ leg.source ctx ≠ none).image RoundLeg.family

@[expose] public noncomputable def views31Charge (T : ℕ → ℕ) (cg : ℕ) (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) : ℕ :=
  ∑ o : RoundOrder ctx.σ, (if o = .prev ∧ 0 < (j : ℕ) then 0
      else ordCharge31 T cg n (gordZ31 ctx raw (roundSlot31 ctx j o))) +
    ∑ f ∈ roundFams31 ctx, repCharge31 T cg n (famZ31 ctx raw j f) (repQ31 ctx raw j f) +
    cg * (ctx.σ + 1)

@[expose] public noncomputable def bdUpdates31 (ctx : Section74Context n) (L : StaticData74 n)
    (j : Fin ctx.rounds) : ℕ :=
  ∑ P ∈ largePieces74 ctx L, ∑ s ∈ L.piece P ∩ L.bd,
    (boundaryInsertions ctx.graph (ctx.radius j) s univ).card

@[expose] public noncomputable def geoFix31 (K : RoundConsts74) (ctx : Section74Context n)
    (L : StaticData74 n) : ℕ :=
  ctx.σ * ∑ P ∈ largePieces74 ctx L, ((25 * K.Qg + 7000 + K.cU) * (L.piece P).card +
    L.pieceGrpCount P * K.Kg + K.c5)

@[expose] public noncomputable def round31Charge (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) : ℕ :=
  cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1) +
      bdUpdates31 ctx L j + ∑ leg : RoundLeg ctx.σ, legCost31 ctx L raw u j leg) +
    (K.Qg + K.Ag + K.cU) * ∑ leg : RoundLeg ctx.σ, legCost31 ctx L raw u j leg +
    geoFix31 K ctx L + views31Charge K.T cg ctx raw j

@[expose] public noncomputable def round31Det (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (j : Fin ctx.rounds) : ℕ :=
  cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1) +
    bdUpdates31 ctx L j) + geoFix31 K ctx L + cg * (ctx.σ + 1)

@[expose] public def round31Coef (K : RoundConsts74) (cg n : ℕ) : ℕ :=
  cg * (lg31 n + 1) + (K.Qg + K.Ag + K.cU)

@[expose] public def viewsUnit31 (T : ℕ → ℕ) (cg n : ℕ) : ℕ := cg * (lg31 n + 1) * (T n + n + 1)

@[expose] public noncomputable def views31Count (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) : ℕ :=
  ∑ o : RoundOrder ctx.σ, (if o = .prev ∧ 0 < (j : ℕ) then 0
      else gordZ31 ctx raw (roundSlot31 ctx j o) + 1) +
    ∑ f ∈ roundFams31 ctx, (famZ31 ctx raw j f + repQ31 ctx raw j f + 1)

public theorem round31Charge_eq (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) (j : Fin ctx.rounds) :
    round31Charge K cg ctx L raw u j =
      round31Det K cg ctx L j +
        round31Coef K cg n * ∑ leg : RoundLeg ctx.σ, legCost31 ctx L raw u j leg +
        viewsUnit31 K.T cg n * views31Count ctx raw j := by
  have h1 : ∀ o : RoundOrder ctx.σ, (if o = .prev ∧ 0 < (j : ℕ) then 0
      else ordCharge31 K.T cg n (gordZ31 ctx raw (roundSlot31 ctx j o))) =
      viewsUnit31 K.T cg n * (if o = .prev ∧ 0 < (j : ℕ) then 0
        else gordZ31 ctx raw (roundSlot31 ctx j o) + 1) := by
    intro o
    split_ifs
    · simp
    · unfold ordCharge31 viewsUnit31; ring
  have h2 : ∀ f, repCharge31 K.T cg n (famZ31 ctx raw j f) (repQ31 ctx raw j f) =
      viewsUnit31 K.T cg n * (famZ31 ctx raw j f + repQ31 ctx raw j f + 1) := by
    intro f
    unfold repCharge31 viewsUnit31
    ring
  unfold round31Charge views31Charge round31Det round31Coef views31Count
  simp only [h1, h2, ← Finset.mul_sum]
  ring

public theorem legPieceCost31_eq (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) (P : Fin L.count) :
    legPieceCost31 ctx L raw u j leg P =
      (pieceGround74 ctx L P).card + (leg.rows ctx L P).card * repQ31 ctx raw j leg.family +
        ∑ i ∈ leg.rows ctx L P, rowRuns (fun x ↦ unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ i x
            && decide (x ∈ pieceGround74 ctx L P))
          ((legSrc31 ctx raw u j leg).filter fun x ↦ decide (x ∈ pieceGround74 ctx L P)) +
        ∑ i ∈ leg.rows ctx L P, rowRuns (fun x ↦ unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ i x
            && decide (x ∈ pieceGround74 ctx L P))
          ((legTgt31 ctx raw u j leg).filter fun x ↦ decide (x ∈ pieceGround74 ctx L P)) +
        pieceExc (leg.rows ctx L P) (unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ)
          (rep31 ctx raw j leg.family) (pieceGround74 ctx L P) :=
  rfl

end Costs

section Legs

variable {n : ℕ}

@[expose] public def legClass31 {σ : ℕ} : RoundLeg σ → CenterClass
  | .step3 _ => .all
  | .step9 _ => .interior
  | .step10 _ => .interior
  | .step13 => .boundary

@[expose] public def legCenters31 {σ : ℕ} (L : StaticData74 n) (leg : RoundLeg σ)
    (p : Fin L.count) : Finset (Fin n) :=
  (legClass31 leg).select (L.piece p) L.bd

@[expose] public def legCode31 {σ : ℕ} : RoundLeg σ → ℕ
  | .step3 t => t
  | .step9 t => σ + t
  | .step10 t => 2 * σ + t
  | .step13 => 3 * σ

public theorem legCode31_injective {σ : ℕ} : Function.Injective (legCode31 (σ := σ)) := by
  intro a b h
  cases a <;> cases b <;> simp only [legCode31] at h
  all_goals first | rfl | omega | (rename_i x y; rw [Fin.ext (by omega : x.val = y.val)])

@[expose] public def prevType31 {σ : ℕ} (t : Fin σ) : Fin σ :=
  ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩

public structure Type31Run (n : ℕ) where
  o3 : Fin n → List (ℕ × ℕ)
  q : Q5Run74 n
  o10 : Fin n → List (ℕ × ℕ)
  o9 : Fin n → List (ℕ × ℕ)
  unionCost : Fin n → ℕ
  cum : Fin n → List (ℕ × ℕ)

public structure Type31Run.Ok (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) (r : Type31Run n) : Prop where
  o3 : ∀ v ∈ L.piece p, RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.search t)))
    (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (r.o3 v)
  q5 : r.q.Ok K ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v)
    (gordOrder31 ctx raw u (roundSlot31 ctx j (.search t))) ((t : ℕ) + 1) p
    (∑ v ∈ L.piece p, (r.o3 v).length)
  o10 : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux t)))
    (pieceGround74 ctx L p) (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (r.o10 v)
  o9 : 0 < (t : ℕ) → ∀ v ∈ L.piece p \ L.bd,
    RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux t)))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (r.o9 v)
  o9_zero : (t : ℕ) = 0 → ∀ v, r.o9 v = []
  union_le : ∀ v ∈ L.piece p \ L.bd,
    r.unionCost v ≤ K.cU * ((r.o9 v).length + (r.o10 v).length + 1)
  cum : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux t)))
    (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (r.cum v)
  cum_bd : ∀ v ∈ L.piece p ∩ L.bd, r.cum v = []

@[expose] public noncomputable def type31Cost (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) (r : Type31Run n) :
    ℕ :=
  conv31Charge cg ctx L raw u j (.step3 t) p + conv31Charge cg ctx L raw u j (.step10 t) p +
    (if 0 < (t : ℕ) then conv31Charge cg ctx L raw u j (.step9 t) p else 0) +
    r.q.cost + ∑ v ∈ L.piece p \ L.bd, r.unionCost v

@[expose] public def conv31Writes (n : ℕ) (dst : Fin 10) (a : ℕ) : Prop :=
  a < 176 ∨ (cstackBase ≤ a ∧ a < cstackBase + 213) ∨ (regionBase n .piece ≤ a ∧ a < legEnd74 n) ∨
    (slotBase74 n dst ≤ a ∧ a < slotBase74 n dst + seg n) ∨
    (repIdBase31 n 73 ≤ a ∧ a < segBase n 32) ∨ (segBase n 32 ≤ a ∧ a < segBase n 37)

@[expose] public def type31Writes (n : ℕ) (a : ℕ) : Prop :=
  a < 176 ∨ (ctl31ConvSrcOrd ≤ a ∧ a ≤ ctl31Leg) ∨ (cstackBase ≤ a ∧ a < seg n) ∨
    (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
    (regionBase n .piece ≤ a ∧ a < segBase n 27) ∨
    (repIdBase31 n 73 ≤ a ∧ a < segBase n 37)

@[expose] public def piece31Writes (n j p c : ℕ) (a : ℕ) : Prop :=
  a < 176 ∨ a = ctl74Item ∨ a = ctl74ItemLeft ∨ a = ctl74NextCur ∨
    (ctl31ConvSrcOrd ≤ a ∧ a ≤ ctl31Leg) ∨ a = dir74Ans ∨ (cstackBase ≤ a ∧ a < seg n) ∨
    (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
    (regionBase n .piece ≤ a ∧ a < segBase n 27) ∨
    (repIdBase31 n 73 ≤ a ∧ a < segBase n 37) ∨
    a = regionBase n (bank74 (j + 1)) + p ∨
    (regionBase n (bank74 (j + 1)) + c ≤ a ∧ a < regionBase n (bank74 (j + 1)) + seg n)

@[expose] public def views31Writes (n : ℕ) (a : ℕ) : Prop :=
  a < 176 ∨ a = ctl74Item ∨ a = ctl74ItemLeft ∨ (cstackBase ≤ a ∧ a < seg n) ∨
    (regionBase n .bfsWork ≤ a ∧ a < regionBase n .views + seg n) ∨
    (segBase n 28 ≤ a ∧ a < segBase n 32)

@[expose] public def round31Writes (n : ℕ) (a : ℕ) : Prop :=
  a < 176 ∨ (ctl74Piece ≤ a ∧ a < low74Dir) ∨ a = dir74Ans ∨ (cstackBase ≤ a ∧ a < seg n) ∨
    (regionBase n .bfsWork ≤ a ∧ a < segBase n 27) ∨ (segBase n 28 ≤ a ∧ a < segBase n 37)

@[expose] public def loop31Writes (n : ℕ) (a : ℕ) : Prop :=
  a < low74Dir ∨ a = dir74Ans ∨ (cstackBase ≤ a ∧ a < seg n) ∨
    (regionBase n .bfsWork ≤ a ∧ a < segBase n 27) ∨ (segBase n 28 ≤ a ∧ a < segBase n 37)

public theorem writes31_keep (n a : ℕ)
    (h : (low74Dir ≤ a ∧ a < cstackBase ∧ a ≠ dir74Ans) ∨ (segBase n 1 ≤ a ∧ a < segBase n 4) ∨
      (segBase n 27 ≤ a ∧ a < segBase n 28)) :
    ¬ round31Writes n a ∧ ¬ loop31Writes n a := by
  have hs := low_le_seg n
  have e : regionBase n .bfsWork = 4 * seg n := rfl
  unfold round31Writes loop31Writes
  unfold low74Dir cstackBase dir74Ans ctl74Piece at *
  unfold segBase at *
  rw [e]
  omega

end Legs

section Specs

@[expose] public def Round31ViewsSpec
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (prog : Stmt) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (ans : ℕ) (m : Mem (wordWidth 96 n)),
    0 < n → Holds m ctl74Round j → RoundState31 Ready ctx L raw u j ans m →
    MemSpec prog m fun k m' ↦
      RoundState31 Ready ctx L raw u j ans m' ∧ OrdersReady31 ctx raw u j m' ∧
      RepReady31 ctx raw j m' ∧ FrameOn (views31Writes n) m m' ∧
      k ≤ views31Charge T cg ctx raw j

@[expose] public def Conv31Spec (prog : Stmt) (cg : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) (s : RoundOrder ctx.σ) (p : Fin L.count)
    (src : Region74) (dst : Fin 10) (Ssrc : ℕ) (rowIn : Fin n → List (ℕ × ℕ))
    (m : Mem (wordWidth 96 n)),
    leg.source ctx = some s → p ∈ largePieces74 ctx L → Static74 m ctx L → Dir31Extra m n →
    OrdersReady31 ctx raw u j m → RepReady31 ctx raw j m → CleanWords (lay31Pos n) n n m →
    ConvSource74 j src dst → regionBase n src ≤ Ssrc →
    Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n →
    RowList74 m Ssrc (L.pieceRows74 p rowIn) →
    (∀ v ∈ L.piece p, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card) →
    (∀ v ∈ legCenters31 L leg p, LocalRuns (gordOrder31 ctx raw u (roundSlot31 ctx j s))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p leg.family v) (rowIn v)) →
    Holds m ctl74Piece p → Holds m ctl31ConvSrcOrd (ordSlot31 ctx.σ s) →
    Holds m ctl31ConvDstOrd (ordSlot31 ctx.σ (leg.target ctx)) → Holds m ctl31ConvSrcRow Ssrc →
    Holds m ctl31ConvDstSlot (slotBase74 n dst) →
    Holds m ctl31ConvFamily (famIdx31 ctx.σ leg.family) →
    Holds m ctl31ConvCenter (classCode74 (legClass31 leg)) → Holds m ctl31Leg (legCode31 leg) →
    MemSpec prog m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      RowList74 m' (slotBase74 n dst) (L.pieceRows74 p out) ∧
      (∀ v ∈ L.piece p, CanonicalRuns (out v) ∧
        ∀ x ∈ out v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      (∀ v ∈ legCenters31 L leg p,
        LocalRuns (gordOrder31 ctx raw u (roundSlot31 ctx j (leg.target ctx)))
          (pieceGround74 ctx L p) (clipRow74 ctx L j p leg.family v) (out v)) ∧
      (∀ v ∈ L.piece p, v ∉ legCenters31 L leg p → out v = []) ∧
      PieceScratch74 ctx L p (gordOrder31 ctx raw u (roundSlot31 ctx j (leg.target ctx))) m' ∧
      Holds m' convRCell74 (pieceGround74 ctx L p).card ∧ Static74 m' ctx L ∧
      CleanWords (lay31Pos n) n n m' ∧ FrameOn (conv31Writes n dst) m m' ∧
      k ≤ conv31Charge cg ctx L raw u j leg p

@[expose] public def Round31TypeSpec (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (Sb : ℕ)
    (prow crow : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    0 < n → p ∈ largePieces74 ctx L → Static74 m ctx L → Dir31Extra m n →
    OrdersReady31 ctx raw u j m → RepReady31 ctx raw j m → CleanWords (lay31Pos n) n n m →
    regionBase n (bank74 j) + bankTable74 n ≤ Sb →
    Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
    RowList74 m Sb (L.pieceRows74 p prow) →
    (∀ v ∈ L.piece p, RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j .prev))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v)) →
    (0 < (t : ℕ) → RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd,
        RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (prevType31 t))))
          (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = []) →
    Holds m ctl74Piece p → Holds m ctl74Item ((t : ℕ) + 1) → Holds m ctl74PieceBase Sb →
    MemSpec prog m fun k m' ↦ ∃ r : Type31Run n,
      r.Ok (Kof n) ctx L raw u j p t ∧
      RowList74 m' (slotBase74 n 1) (L.pieceRows74 p r.o3) ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
      RowList74 m' Sb (L.pieceRows74 p prow) ∧ Static74 m' ctx L ∧ Dir31Extra m' n ∧
      OrdersReady31 ctx raw u j m' ∧ RepReady31 ctx raw j m' ∧ CleanWords (lay31Pos n) n n m' ∧
      FrameOn (type31Writes n) m m' ∧
      k ≤ type31Cost cg ctx L raw u j p t r + cg * (n + 1)

@[expose] public def Round31PieceSpec (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ))
    (m : Mem (wordWidth 96 n)),
    Holds m ctl74Round j → ans < 2 ^ wordWidth 96 n →
    0 < n → p ∈ largePieces74 ctx L → Static74 m ctx L → Dir31Extra m n →
    OrdersReady31 ctx raw u j m → RepReady31 ctx raw j m → CleanWords (lay31Pos n) n n m →
    regionBase n (bank74 j) + bankTable74 n ≤ Sb →
    Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
    RowList74 m Sb (L.pieceRows74 p prow) →
    (∀ v ∈ L.piece p, RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j .prev))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v)) →
    bankTable74 n ≤ c →
    c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n →
    Holds m ctl74Piece p → Holds m ctl74PieceBase Sb → Holds m ctl74NextCur c →
    Holds m dir74Ans ans →
    MemSpec prog m fun k m' ↦ ∃ (tr : Fin ctx.σ → Type31Run n) (o13 : Fin n → List (ℕ × ℕ))
      (bdCost : Fin n → ℕ) (next : Fin n → List (ℕ × ℕ)),
      (∀ t, (tr t).Ok (Kof n) ctx L raw u j p t) ∧
      (∀ s ∈ L.piece p ∩ L.bd,
        RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (lastType ctx))))
          (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull s) (o13 s)) ∧
      (∀ s ∈ L.piece p ∩ L.bd, bdCost s ≤
        76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card +
        220 * (o13 s).length +
        570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
          (Nat.clog 2 (n + 2) + 1)) + 510) ∧
      (∀ v ∈ L.piece p \ L.bd, next v = (tr (lastType ctx)).cum v) ∧
      (∀ v ∈ L.piece p,
        RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (lastType ctx))))
          (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) v) (next v)) ∧
      Holds m' (regionBase n (bank74 (j + 1)) + (p : ℕ)) c ∧
      RowList74 m' (regionBase n (bank74 (j + 1)) + c) (L.pieceRows74 p next) ∧
      Holds m' ctl74NextCur (c + rowListCells (L.pieceRows74 p next)) ∧
      Holds m' dir74Ans (max ans (pieceReadout74 ctx L j p)) ∧
      Static74 m' ctx L ∧ Dir31Extra m' n ∧ OrdersReady31 ctx raw u j m' ∧
      RepReady31 ctx raw j m' ∧ CleanWords (lay31Pos n) n n m' ∧
      FrameOn (piece31Writes n j p c) m m' ∧
      k ≤ ∑ t : Fin ctx.σ, type31Cost cg ctx L raw u j p t (tr t) +
        conv31Charge cg ctx L raw u j .step13 p + ∑ s ∈ L.piece p ∩ L.bd, bdCost s +
        cg * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p, (next v).length)

@[expose] public def Round31DriverSpecAt
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (prog : Stmt) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → (∀ n, (Kof n).T = T) → ReadyAnsFrame74 Ready →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j j' : Fin ctx.rounds) (ans : ℕ) (m : Mem (wordWidth 96 n)),
    0 < n → (j : ℕ) < ctx.activeRounds → (j' : ℕ) = j + 1 → Holds m ctl74Round j →
    ans < 2 ^ wordWidth 96 n → RoundState31 Ready ctx L raw u j ans m →
    MemSpec prog m fun k m' ↦
      RoundState31 Ready ctx L raw u j' (max ans (roundReadout74 ctx L j)) m' ∧
      Same ctl74Round ctl74Piece m m' ∧ FrameOn (round31Writes n) m m' ∧
      k ≤ round31Charge (Kof n) cg ctx L raw u j

@[expose] public def Rounds31LoopSpecAt
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (prog : Stmt) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → (∀ n, (Kof n).T = T) → ReadyAnsFrame74 Ready →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j0 : Fin ctx.rounds) (ans0 : ℕ) (m : Mem (wordWidth 96 n)),
    0 < n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → ctx.Δ ^ 2 ≤ n →
    RoundState31 Ready ctx L raw u j0 ans0 m →
    MemSpec prog m fun k m' ↦
      Holds m' dir74Ans (answerAfter74 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
      FrameOn (loop31Writes n) m m' ∧
      k ≤ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          round31Charge (Kof n) cg ctx L raw u j else 0) + cg * (ctx.activeRounds + 1)

public theorem delta_le_of_sq_le {Δ n : ℕ} (h : Δ ^ 2 ≤ n) : Δ ≤ n :=
  le_trans (Nat.le_self_pow (by norm_num) Δ) h

@[expose] public def ImprovedRoundTarget31 (prog : Stmt) (cg : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧
    Round31DriverSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
      (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) prog cg

end Specs

section RepFit

public theorem repQ31_le {n : ℕ} (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (f : RoundRowFamily) : repQ31 ctx raw j f ≤ n := by
  unfold repQ31
  exact (card_image_le).trans (by simp)

public theorem repIdBase31_fits (n : ℕ) {f : ℕ} (hf : f < 73) :
    segBase n 31 ≤ repIdBase31 n f ∧ repIdBase31 n f + (2 * n + 1) ≤ segBase n 32 := by
  have q := quadratic_le_seg n
  have m : (f + 1) * (2 * n + 1) ≤ 73 * (2 * n + 1) := Nat.mul_le_mul_right _ (by omega)
  have e : repIdBase31 n f + (2 * n + 1) = segBase n 31 + (f + 1) * (2 * n + 1) := by
    unfold repIdBase31 lay31RepIdArr lay31RepId; ring
  have s : segBase n 32 = segBase n 31 + seg n := by unfold segBase; ring
  have hP : segBase n 31 ≤ repIdBase31 n f := by
    unfold repIdBase31 lay31RepIdArr lay31RepId; omega
  refine ⟨hP, ?_⟩
  rw [e, s]
  nlinarith

public theorem repTabBase31_fits (n : ℕ) {f : ℕ} (hf : f < 73) :
    seg n ≤ repTabBase31 n f ∧ repTabBase31 n f + n * n < segBase n 31 :=
  lay31_repTable_range le_rfl hf

end RepFit

section Frames

variable {n : ℕ}

public theorem repIdTop31 (n : ℕ) :
    segBase n 31 ≤ repIdBase31 n 73 ∧ repIdBase31 n 73 ≤ segBase n 32 := by
  obtain ⟨h1, h2⟩ := repIdBase31_fits n (f := 72) (by norm_num)
  have e : repIdBase31 n 72 + (2 * n + 1) = repIdBase31 n 73 := by unfold repIdBase31; ring
  exact ⟨h1.trans (by unfold repIdBase31; omega), e ▸ h2⟩

public theorem piece31Writes_keep (n j p c a : ℕ) (hp : p < seg n)
    (h : segBase n 27 ≤ a ∧ a < repIdBase31 n 73) : ¬ piece31Writes n j p c a := by
  have hs := low_le_seg n
  have top := repIdTop31 n
  have hb := bank74_index (j + 1)
  have hb2 : (j + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hbank : regionBase n (bank74 (j + 1)) + seg n ≤ segBase n 27 := by
    unfold regionBase segBase
    rw [hb]
    have : (9 + (j + 1) % 2) * seg n ≤ 10 * seg n := Nat.mul_le_mul_right _ (by omega)
    omega
  have sv : regionBase n .sort = 7 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have pv : regionBase n .piece = 11 * seg n := rfl
  unfold piece31Writes
  unfold ctl74Item ctl74ItemLeft ctl74NextCur ctl31ConvSrcOrd ctl31Leg dir74Ans cstackBase at *
  unfold segBase at *
  rw [sv, vv, pv]
  omega

public theorem conv31Writes_sub_type (n : ℕ) (dst : Fin 10) (a : ℕ) (h : conv31Writes n dst a) :
    type31Writes n a := by
  have q := slotBase74_query n dst
  have pk : regionBase n .piece + seg n ≤ slotBase74 n dst :=
    regionBase_le (by simp only [Region74.index]; omega)
  have le := legEnd74_le n
  have hs := quadratic_le_seg n
  have top := repIdTop31 n
  have pv : regionBase n .piece = 11 * seg n := rfl
  have qv : regionBase n .query = 23 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s31 : segBase n 31 = 31 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s37 : segBase n 37 = 37 * seg n := rfl
  have sq := (lay31_sq_facts n).1
  have h469 : 469 ≤ seg n := by nlinarith
  unfold conv31Writes at h
  unfold type31Writes
  unfold cstackBase at *
  omega

public theorem type31Writes_sub_piece (n j p c a : ℕ) (h : type31Writes n a) :
    piece31Writes n j p c a := by
  unfold type31Writes at h
  unfold piece31Writes
  omega

public theorem piece31Writes_sub_round (n j p c a : ℕ) (hp : p < seg n)
    (h : piece31Writes n j p c a) : round31Writes n a := by
  have hs := low_le_seg n
  have top := repIdTop31 n
  have hb := bank74_index (j + 1)
  have hbank : 9 * seg n ≤ regionBase n (bank74 (j + 1)) ∧
      regionBase n (bank74 (j + 1)) + seg n ≤ segBase n 27 := by
    unfold regionBase segBase
    rw [hb]
    have h1 : (9 + (j + 1) % 2) * seg n ≤ 10 * seg n :=
      Nat.mul_le_mul_right _ (by have := Nat.mod_lt (j + 1) (show 0 < 2 by norm_num); omega)
    have h2 : 9 * seg n ≤ (9 + (j + 1) % 2) * seg n := Nat.mul_le_mul_right _ (by omega)
    omega
  have bwv : regionBase n .bfsWork = 4 * seg n := rfl
  have sv : regionBase n .sort = 7 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have pv : regionBase n .piece = 11 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have s31 : segBase n 31 = 31 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s37 : segBase n 37 = 37 * seg n := rfl
  unfold piece31Writes at h
  unfold round31Writes
  unfold ctl74Item ctl74ItemLeft ctl74NextCur ctl31ConvSrcOrd ctl31Leg ctl74Piece low74Dir
    dir74Ans cstackBase at *
  omega

public theorem round31Writes_sub_loop (n a : ℕ) (h : round31Writes n a) : loop31Writes n a := by
  unfold round31Writes at h
  unfold loop31Writes
  unfold ctl74Piece low74Dir at *
  omega

public theorem conv31Writes_keep (n : ℕ) (dst : Fin 10) (a : ℕ)
    (h : segBase n 27 ≤ a ∧ a < repIdBase31 n 73) : ¬ conv31Writes n dst a :=
  fun hc ↦ piece31Writes_keep n 0 0 0 a (lay31_seg_pos n) h (type31Writes_sub_piece n 0 0 0 a
    (conv31Writes_sub_type n dst a hc))

public theorem RepReady31.of_frame {ctx : Section74Context n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {W : ℕ → Prop} {m m' : Mem (wordWidth 96 n)} (hσ : ctx.σ ≤ 36)
    (h : RepReady31 ctx raw j m) (fr : FrameOn W m m')
    (hW : ∀ a, segBase n 30 ≤ a → a < repIdBase31 n 73 → ¬ W a) : RepReady31 ctx raw j m' := by
  intro leg hs
  obtain ⟨h1, h2, h3, h4⟩ := h leg hs
  set fi := famIdx31 ctx.σ leg.family
  have hfi : fi < 73 := by have := famIdx31_lt leg; omega
  have top := repIdTop31 n
  have qn := repQ31_le ctx raw j leg.family
  have hw : segBase n 32 ≤ 2 ^ wordWidth 96 n := by
    have := segments_fit n; unfold segBase; omega
  have s30 : segBase n 30 + seg n = segBase n 31 := by unfold segBase; ring
  have Ifit : segBase n 31 ≤ repIdBase31 n fi ∧ repIdBase31 n fi + (2 * n + 1) ≤ repIdBase31 n 73 := by
    refine ⟨by unfold repIdBase31 lay31RepIdArr lay31RepId; omega, ?_⟩
    have : (fi + 1) * (2 * n + 1) ≤ 73 * (2 * n + 1) := Nat.mul_le_mul_right _ (by omega)
    unfold repIdBase31
    nlinarith
  obtain ⟨Bfit1, Bfit2⟩ := repTabBase31_fits n hfi
  have B30 : segBase n 30 ≤ repTabBase31 n fi := by
    unfold repTabBase31 lay31RepTable lay31RepTab; omega
  have keep : ∀ a, segBase n 30 ≤ a → a < repIdBase31 n 73 → ∀ v, Holds m a v → Holds m' a v :=
    fun a l u v hv ↦ (fr.read (by omega) (hW a l u)).trans hv
  refine ⟨fun x ↦ keep _ (by omega) (by omega) _ (h1 x), fun a ↦ keep _ (by omega) ?_ _ (h2 a),
    keep _ (by omega) (by omega) _ h3, fun a s ↦ keep _ (by omega) ?_ _ (h4 a s)⟩
  · have := a.isLt; omega
  · have ha := a.isLt
    have hs := s.isLt
    have : ((a : ℕ) + 1) * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
    nlinarith

end Frames

section Adequacy

variable {n : ℕ}

public theorem sum_roundLeg {σ : ℕ} (f : RoundLeg σ → ℕ) :
    ∑ leg : RoundLeg σ, f leg =
      ∑ t : Fin σ, (f (.step3 t) + f (.step9 t) + f (.step10 t)) + f .step13 := by
  rw [← (RoundLeg.equivSum (σ := σ)).symm.sum_comp f]
  simp only [Fintype.sum_sum_type]
  simp [RoundLeg.equivSum, Finset.sum_add_distrib]
  ring

public theorem views31Charge_eq (T : ℕ → ℕ) (cg : ℕ) (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) :
    views31Charge T cg ctx raw j = viewsUnit31 T cg n * views31Count ctx raw j + cg * (ctx.σ + 1) := by
  have h1 : ∀ o : RoundOrder ctx.σ, (if o = .prev ∧ 0 < (j : ℕ) then 0
      else ordCharge31 T cg n (gordZ31 ctx raw (roundSlot31 ctx j o))) =
      viewsUnit31 T cg n * (if o = .prev ∧ 0 < (j : ℕ) then 0
        else gordZ31 ctx raw (roundSlot31 ctx j o) + 1) := by
    intro o
    split_ifs
    · simp
    · unfold ordCharge31 viewsUnit31; ring
  have h2 : ∀ f, repCharge31 T cg n (famZ31 ctx raw j f) (repQ31 ctx raw j f) =
      viewsUnit31 T cg n * (famZ31 ctx raw j f + repQ31 ctx raw j f + 1) := by
    intro f
    unfold repCharge31 viewsUnit31
    ring
  unfold views31Charge views31Count
  simp only [h1, h2, ← Finset.mul_sum]
  ring

public theorem views31Charge_mono (T : ℕ → ℕ) {cg cg' : ℕ} (h : cg ≤ cg')
    (ctx : Section74Context n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds) : views31Charge T cg ctx raw j ≤ views31Charge T cg' ctx raw j := by
  rw [views31Charge_eq, views31Charge_eq]
  unfold viewsUnit31
  gcongr

public theorem type31Cost_le (K : RoundConsts74) (cgP : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) (r : Type31Run n)
    (hok : r.Ok K ctx L raw u j p t)
    (ho3 : ∑ v ∈ L.piece p, (r.o3 v).length ≤ legPieceCost31 ctx L raw u j (.step3 t) p)
    (hout : ∑ v ∈ L.piece p \ L.bd, (r.q.out v).length ≤
      legPieceCost31 ctx L raw u j (.step10 t) p)
    (ho9 : ∑ v ∈ L.piece p \ L.bd, (r.o9 v).length ≤ legPieceCost31 ctx L raw u j (.step9 t) p)
    (ho10 : ∑ v ∈ L.piece p \ L.bd, (r.o10 v).length ≤
      legPieceCost31 ctx L raw u j (.step10 t) p) :
    type31Cost cgP ctx L raw u j p t r ≤
      (cgP * (lg31 n + 1) + (K.Qg + K.Ag + K.cU)) *
          (legPieceCost31 ctx L raw u j (.step3 t) p + legPieceCost31 ctx L raw u j (.step9 t) p +
            legPieceCost31 ctx L raw u j (.step10 t) p) +
        3 * (cgP * (lg31 n + 1) * (n + 1)) +
        ((25 * K.Qg + 7000 + K.cU) * (L.piece p).card + L.pieceGrpCount p * K.Kg + K.c5) := by
  have hq := hok.q5.cost_le
  have ht := hok.q5.targets_le
  have hU : ∑ v ∈ L.piece p \ L.bd, r.unionCost v ≤
      K.cU * (∑ v ∈ L.piece p \ L.bd, (r.o9 v).length + ∑ v ∈ L.piece p \ L.bd, (r.o10 v).length +
        (L.piece p \ L.bd).card) := by
    calc ∑ v ∈ L.piece p \ L.bd, r.unionCost v
        ≤ ∑ v ∈ L.piece p \ L.bd, K.cU * ((r.o9 v).length + (r.o10 v).length + 1) :=
          sum_le_sum hok.union_le
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  have hcard : (L.piece p \ L.bd).card ≤ (L.piece p).card := card_le_card sdiff_subset
  have m1 := Nat.mul_le_mul_left K.Qg (Nat.add_le_add hout ht)
  have m2 := Nat.mul_le_mul_left K.Ag ho3
  have m3 := Nat.mul_le_mul_left K.cU (Nat.add_le_add (Nat.add_le_add ho9 ho10) hcard)
  have hc9 : (if 0 < (t : ℕ) then conv31Charge cgP ctx L raw u j (.step9 t) p else 0) ≤
      cgP * (lg31 n + 1) * (legPieceCost31 ctx L raw u j (.step9 t) p + n + 1) := by
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have e3 : conv31Charge cgP ctx L raw u j (.step3 t) p =
      cgP * (lg31 n + 1) * (legPieceCost31 ctx L raw u j (.step3 t) p + n + 1) := rfl
  have e10 : conv31Charge cgP ctx L raw u j (.step10 t) p =
      cgP * (lg31 n + 1) * (legPieceCost31 ctx L raw u j (.step10 t) p + n + 1) := rfl
  unfold type31Cost
  rw [e3, e10]
  linarith [Nat.zero_le (K.Qg * (legPieceCost31 ctx L raw u j (.step3 t) p +
      legPieceCost31 ctx L raw u j (.step9 t) p)),
    Nat.zero_le (K.Ag * (legPieceCost31 ctx L raw u j (.step9 t) p +
      legPieceCost31 ctx L raw u j (.step10 t) p)),
    Nat.zero_le (K.cU * legPieceCost31 ctx L raw u j (.step3 t) p)]

public theorem piece31Cost_le (K : RoundConsts74) (cgP : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (tr : Fin ctx.σ → Type31Run n)
    (o13 bdCost : Fin n → ℕ) (next : Fin n → List (ℕ × ℕ)) (kP : ℕ)
    (hok : ∀ t, (tr t).Ok K ctx L raw u j p t)
    (hbd : ∀ s ∈ L.piece p ∩ L.bd, bdCost s ≤
      76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card + 220 * o13 s +
      570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
        (Nat.clog 2 (n + 2) + 1)) + 510)
    (hkP : kP ≤ ∑ t : Fin ctx.σ, type31Cost cgP ctx L raw u j p t (tr t) +
      conv31Charge cgP ctx L raw u j .step13 p + ∑ s ∈ L.piece p ∩ L.bd, bdCost s +
      cgP * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p, (next v).length))
    (ho3 : ∀ t, ∑ v ∈ L.piece p, ((tr t).o3 v).length ≤
      legPieceCost31 ctx L raw u j (.step3 t) p)
    (hout : ∀ t, ∑ v ∈ L.piece p \ L.bd, ((tr t).q.out v).length ≤
      legPieceCost31 ctx L raw u j (.step10 t) p)
    (ho9 : ∀ t, ∑ v ∈ L.piece p \ L.bd, ((tr t).o9 v).length ≤
      legPieceCost31 ctx L raw u j (.step9 t) p)
    (ho10 : ∀ t, ∑ v ∈ L.piece p \ L.bd, ((tr t).o10 v).length ≤
      legPieceCost31 ctx L raw u j (.step10 t) p)
    (ho13 : ∑ s ∈ L.piece p ∩ L.bd, o13 s ≤ legPieceCost31 ctx L raw u j .step13 p)
    (hnext : ∑ v ∈ L.piece p, (next v).length ≤
      legPieceCost31 ctx L raw u j (.step9 (lastType ctx)) p +
        legPieceCost31 ctx L raw u j (.step10 (lastType ctx)) p +
        legPieceCost31 ctx L raw u j .step13 p +
        ∑ s ∈ L.piece p ∩ L.bd,
          (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card) :
    kP ≤ (cgP * (lg31 n + 1) + (K.Qg + K.Ag + K.cU) + 220 + cgP) *
          ∑ leg : RoundLeg ctx.σ, legPieceCost31 ctx L raw u j leg p +
        (570 * (lg31 n + 1) + cgP) * ∑ s ∈ L.piece p ∩ L.bd,
          (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card +
        76 * ∑ s ∈ L.piece p ∩ L.bd, (boundaryInsertions ctx.graph (ctx.radius j) s univ).card +
        ctx.σ * ((25 * K.Qg + 7000 + K.cU) * (L.piece p).card + L.pieceGrpCount p * K.Kg + K.c5) +
        (4 * cgP + 510) * ((lg31 n + 1) * ((ctx.σ + 1) * (n + 1))) := by
  set G := (25 * K.Qg + 7000 + K.cU) * (L.piece p).card + L.pieceGrpCount p * K.Kg + K.c5
  set a : RoundLeg ctx.σ → ℕ := fun leg ↦ legPieceCost31 ctx L raw u j leg p with ha
  set S := ∑ t : Fin ctx.σ, (a (.step3 t) + a (.step9 t) + a (.step10 t)) with hS
  set IW := ∑ s ∈ L.piece p ∩ L.bd,
    (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card
  set BD := ∑ s ∈ L.piece p ∩ L.bd, (boundaryInsertions ctx.graph (ctx.radius j) s univ).card
  have hΛ : ∑ leg : RoundLeg ctx.σ, a leg = S + a .step13 := sum_roundLeg a
  have hT : ∑ t : Fin ctx.σ, type31Cost cgP ctx L raw u j p t (tr t) ≤
      (cgP * (lg31 n + 1) + (K.Qg + K.Ag + K.cU)) * S + ctx.σ * (3 * (cgP * (lg31 n + 1) * (n + 1))) + ctx.σ * G := by
    calc ∑ t : Fin ctx.σ, type31Cost cgP ctx L raw u j p t (tr t)
        ≤ ∑ t : Fin ctx.σ, ((cgP * (lg31 n + 1) + (K.Qg + K.Ag + K.cU)) * (a (.step3 t) + a (.step9 t) + a (.step10 t)) +
            3 * (cgP * (lg31 n + 1) * (n + 1)) + G) :=
          sum_le_sum fun t _ ↦ type31Cost_le K cgP ctx L raw u j p t (tr t) (hok t) (ho3 t)
            (hout t) (ho9 t) (ho10 t)
      _ = (cgP * (lg31 n + 1) + (K.Qg + K.Ag + K.cU)) * S + ctx.σ * (3 * (cgP * (lg31 n + 1) * (n + 1))) + ctx.σ * G := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  have hlast : a (.step3 (lastType ctx)) + a (.step9 (lastType ctx)) + a (.step10 (lastType ctx))
      ≤ S :=
    single_le_sum (f := fun t : Fin ctx.σ ↦ a (.step3 t) + a (.step9 t) + a (.step10 t))
      (fun _ _ ↦ Nat.zero_le _) (mem_univ _)
  have hB : ∑ s ∈ L.piece p ∩ L.bd, bdCost s ≤
      76 * BD + 220 * ∑ s ∈ L.piece p ∩ L.bd, o13 s + 570 * (IW * (lg31 n + 1)) +
        510 * (L.piece p ∩ L.bd).card := by
    calc ∑ s ∈ L.piece p ∩ L.bd, bdCost s
        ≤ ∑ s ∈ L.piece p ∩ L.bd, (76 * (boundaryInsertions ctx.graph (ctx.radius j) s
            Finset.univ).card + 220 * o13 s +
            570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
              (Nat.clog 2 (n + 2) + 1)) + 510) := sum_le_sum hbd
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
            smul_eq_mul]
          ring
  have hbdn : (L.piece p ∩ L.bd).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hX1 : 1 ≤ lg31 n + 1 := by omega
  have N1 : ctx.σ * (3 * (cgP * (lg31 n + 1) * (n + 1))) + cgP * (lg31 n + 1) * (n + 1) ≤ 3 * (cgP * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1))) := by
    calc ctx.σ * (3 * (cgP * (lg31 n + 1) * (n + 1))) + cgP * (lg31 n + 1) * (n + 1) = cgP * (lg31 n + 1) * (n + 1) * (3 * ctx.σ + 1) := by ring
      _ ≤ cgP * (lg31 n + 1) * (n + 1) * (3 * (ctx.σ + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * (cgP * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1))) := by ring
  have N2 : cgP * ((ctx.σ + 1) * (n + 1)) ≤ cgP * ((lg31 n + 1) * ((ctx.σ + 1) * (n + 1))) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have N3 : n ≤ (lg31 n + 1) * ((ctx.σ + 1) * (n + 1)) :=
    calc n ≤ (ctx.σ + 1) * (n + 1) := by nlinarith
      _ ≤ (lg31 n + 1) * ((ctx.σ + 1) * (n + 1)) := Nat.le_mul_of_pos_left _ (by omega)
  have hcC : cgP * (lg31 n + 1) ≤ cgP * (lg31 n + 1) + (K.Qg + K.Ag + K.cU) := by omega
  have M1 := Nat.mul_le_mul_right (a .step13) hcC
  have ho13' : ∑ s ∈ L.piece p ∩ L.bd, o13 s ≤ a .step13 := ho13
  have M2 := Nat.mul_le_mul_left 220 ho13'
  have hnext' : ∑ v ∈ L.piece p, (next v).length ≤ (S + a .step13) + IW := by
    have := hnext
    simp only [ha] at hlast ⊢
    omega
  have M3 := Nat.mul_le_mul_left cgP hnext'
  have M4 := Nat.mul_le_mul_left 510 (hbdn.trans N3)
  have hc13 : conv31Charge cgP ctx L raw u j .step13 p = cgP * (lg31 n + 1) * (a .step13 + n + 1) := rfl
  rw [hΛ]
  rw [hc13] at hkP
  linarith [Nat.zero_le S, Nat.zero_le (a .step13), Nat.zero_le (cgP * S), Nat.zero_le (cgP * IW)]

public theorem adequate31_consts {cg cgP cgD l N : ℕ} (hcg : 4 * cgP + cgD + 570 ≤ cg) :
    cgP * (l + 1) + 220 + cgP ≤ cg * (l + 1) ∧ 570 * (l + 1) + cgP ≤ cg * (l + 1) ∧
      76 ≤ cg * (l + 1) ∧ (4 * cgP + 510) * N + cgD * (N + 1) ≤ cg * (N + 1) := by
  have H := Nat.mul_le_mul_right (l + 1) hcg
  have H2 := Nat.mul_le_mul_right (N + 1) hcg
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

public theorem round31Charge_adequate (K : RoundConsts74) {cg cgP cgV cgD : ℕ}
    (hcg : 4 * cgP + cgD + 570 ≤ cg) (hcgV : cgV ≤ cg) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) (j : Fin ctx.rounds) (tr : Fin L.count → Fin ctx.σ → Type31Run n)
    (o13 bdCost : Fin L.count → Fin n → ℕ) (next : Fin L.count → Fin n → List (ℕ × ℕ))
    (kP : Fin L.count → ℕ) (kV kD : ℕ)
    (hok : ∀ p ∈ largePieces74 ctx L, ∀ t, (tr p t).Ok K ctx L raw u j p t)
    (hbd : ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p ∩ L.bd, bdCost p s ≤
      76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card + 220 * o13 p s +
      570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
        (Nat.clog 2 (n + 2) + 1)) + 510)
    (hkP : ∀ p ∈ largePieces74 ctx L, kP p ≤
      ∑ t : Fin ctx.σ, type31Cost cgP ctx L raw u j p t (tr p t) +
        conv31Charge cgP ctx L raw u j .step13 p + ∑ s ∈ L.piece p ∩ L.bd, bdCost p s +
        cgP * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p, (next p v).length))
    (hkV : kV ≤ views31Charge K.T cgV ctx raw j)
    (hkD : kD ≤ cgD * ((lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1))))
    (ho3 : ∀ p ∈ largePieces74 ctx L, ∀ t, ∑ v ∈ L.piece p, ((tr p t).o3 v).length ≤
      legPieceCost31 ctx L raw u j (.step3 t) p)
    (hout : ∀ p ∈ largePieces74 ctx L, ∀ t, ∑ v ∈ L.piece p \ L.bd, ((tr p t).q.out v).length ≤
      legPieceCost31 ctx L raw u j (.step10 t) p)
    (ho9 : ∀ p ∈ largePieces74 ctx L, ∀ t, ∑ v ∈ L.piece p \ L.bd, ((tr p t).o9 v).length ≤
      legPieceCost31 ctx L raw u j (.step9 t) p)
    (ho10 : ∀ p ∈ largePieces74 ctx L, ∀ t, ∑ v ∈ L.piece p \ L.bd, ((tr p t).o10 v).length ≤
      legPieceCost31 ctx L raw u j (.step10 t) p)
    (ho13 : ∀ p ∈ largePieces74 ctx L, ∑ s ∈ L.piece p ∩ L.bd, o13 p s ≤
      legPieceCost31 ctx L raw u j .step13 p)
    (hnext : ∀ p ∈ largePieces74 ctx L, ∑ v ∈ L.piece p, (next p v).length ≤
      legPieceCost31 ctx L raw u j (.step9 (lastType ctx)) p +
        legPieceCost31 ctx L raw u j (.step10 (lastType ctx)) p +
        legPieceCost31 ctx L raw u j .step13 p +
        ∑ s ∈ L.piece p ∩ L.bd,
          (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card)
    (hins : ∑ p ∈ largePieces74 ctx L, ∑ s ∈ L.piece p ∩ L.bd,
      (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card ≤
        insertWork ctx L j) :
    kV + ∑ p ∈ largePieces74 ctx L, kP p + kD ≤ round31Charge K cg ctx L raw u j := by
  set Λ : Fin L.count → ℕ := fun p ↦ ∑ leg : RoundLeg ctx.σ, legPieceCost31 ctx L raw u j leg p
  set IWP : Fin L.count → ℕ := fun p ↦ ∑ s ∈ L.piece p ∩ L.bd,
    (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card
  set BDP : Fin L.count → ℕ := fun p ↦ ∑ s ∈ L.piece p ∩ L.bd,
    (boundaryInsertions ctx.graph (ctx.radius j) s univ).card
  set G : Fin L.count → ℕ := fun p ↦
    (25 * K.Qg + 7000 + K.cU) * (L.piece p).card + L.pieceGrpCount p * K.Kg + K.c5
  have hP : ∑ p ∈ largePieces74 ctx L, kP p ≤
      (cgP * (lg31 n + 1) + (K.Qg + K.Ag + K.cU) + 220 + cgP) * ∑ p ∈ largePieces74 ctx L, Λ p +
        (570 * (lg31 n + 1) + cgP) * ∑ p ∈ largePieces74 ctx L, IWP p +
        76 * ∑ p ∈ largePieces74 ctx L, BDP p + ctx.σ * ∑ p ∈ largePieces74 ctx L, G p +
        (largePieces74 ctx L).card *
          ((4 * cgP + 510) * ((lg31 n + 1) * ((ctx.σ + 1) * (n + 1)))) := by
    calc ∑ p ∈ largePieces74 ctx L, kP p
        ≤ ∑ p ∈ largePieces74 ctx L,
            ((cgP * (lg31 n + 1) + (K.Qg + K.Ag + K.cU) + 220 + cgP) * Λ p +
              (570 * (lg31 n + 1) + cgP) * IWP p + 76 * BDP p + ctx.σ * G p +
              (4 * cgP + 510) * ((lg31 n + 1) * ((ctx.σ + 1) * (n + 1)))) :=
          sum_le_sum fun p hp ↦ piece31Cost_le K cgP ctx L raw u j p (tr p) (o13 p) (bdCost p)
            (next p) (kP p) (hok p hp) (hbd p hp) (hkP p hp) (ho3 p hp) (hout p hp) (ho9 p hp)
            (ho10 p hp) (ho13 p hp) (hnext p hp)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
  have hLeg : ∑ leg : RoundLeg ctx.σ, legCost31 ctx L raw u j leg =
      ∑ p ∈ largePieces74 ctx L, Λ p + insertWork ctx L j := by
    unfold legCost31
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp
    rfl
  have hV := hkV.trans (views31Charge_mono K.T hcgV ctx raw j)
  have hgeo : geoFix31 K ctx L = ctx.σ * ∑ p ∈ largePieces74 ctx L, G p := rfl
  have hbdu : bdUpdates31 ctx L j = ∑ p ∈ largePieces74 ctx L, BDP p := rfl
  obtain ⟨F1, F2, F3, F5⟩ := adequate31_consts (l := lg31 n) (N := (largePieces74 ctx L).card) hcg
  have F4 : (largePieces74 ctx L).card *
        ((4 * cgP + 510) * ((lg31 n + 1) * ((ctx.σ + 1) * (n + 1)))) +
      cgD * ((lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1))) ≤
      cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1)) := by
    have h := F5
    calc (largePieces74 ctx L).card *
          ((4 * cgP + 510) * ((lg31 n + 1) * ((ctx.σ + 1) * (n + 1)))) +
        cgD * ((lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1)))
        = ((4 * cgP + 510) * (largePieces74 ctx L).card +
            cgD * ((largePieces74 ctx L).card + 1)) * ((lg31 n + 1) * ((ctx.σ + 1) * (n + 1))) := by
          ring
      _ ≤ cg * ((largePieces74 ctx L).card + 1) * ((lg31 n + 1) * ((ctx.σ + 1) * (n + 1))) :=
          Nat.mul_le_mul_right _ h
      _ = cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1)) := by
          ring
  have E1 := Nat.mul_le_mul_right (∑ p ∈ largePieces74 ctx L, Λ p) F1
  have E2 := Nat.mul_le_mul_right (∑ p ∈ largePieces74 ctx L, IWP p) F2
  have E3 := Nat.mul_le_mul_right (∑ p ∈ largePieces74 ctx L, BDP p) F3
  have E4 := Nat.mul_le_mul_left (cg * (lg31 n + 1)) hins
  unfold round31Charge
  rw [hLeg, hgeo, hbdu]
  linarith only [hP, hV, hkD, E1, E2, E3, E4, F4,
    Nat.zero_le ((K.Qg + K.Ag + K.cU) * ∑ p ∈ largePieces74 ctx L, Λ p),
    Nat.zero_le ((K.Qg + K.Ag + K.cU) * insertWork ctx L j)]

end Adequacy

end ImproveAudit

#print axioms ImproveAudit.rounds31_pos
#print axioms ImproveAudit.GOrd.slot_lt
#print axioms ImproveAudit.GOrd.slot_injective
#print axioms ImproveAudit.GOrd.viewRows_pos
#print axioms ImproveAudit.machOrder31_congr
#print axioms ImproveAudit.gord31_perm
#print axioms ImproveAudit.map_gordOrder31
#print axioms ImproveAudit.roundSlot31_injective
#print axioms ImproveAudit.roundRow31_injective
#print axioms ImproveAudit.ledgerOrder_roundTape31
#print axioms ImproveAudit.uavg_roundTape31
#print axioms ImproveAudit.smpReadTable_drawsAt31
#print axioms ImproveAudit.ordSlot31_le
#print axioms ImproveAudit.ordSlot31_injective
#print axioms ImproveAudit.repList31_length
#print axioms ImproveAudit.repId31_lt
#print axioms ImproveAudit.famIdx31_lt
#print axioms ImproveAudit.famIdx31_inj
#print axioms ImproveAudit.roundState74_iff_core
#print axioms ImproveAudit.roundState31_iff_core
#print axioms ImproveAudit.legCost31_eq_ledger
#print axioms ImproveAudit.round31Charge_eq
#print axioms ImproveAudit.legPieceCost31_eq
#print axioms ImproveAudit.legCode31_injective
#print axioms ImproveAudit.writes31_keep
#print axioms ImproveAudit.delta_le_of_sq_le
#print axioms ImproveAudit.repQ31_le
#print axioms ImproveAudit.repIdBase31_fits
#print axioms ImproveAudit.repTabBase31_fits
#print axioms ImproveAudit.drawsAt31_cap
#print axioms ImproveAudit.drawsAt31_of_smpArray
#print axioms ImproveAudit.sum_roundLeg
#print axioms ImproveAudit.views31Charge_eq
#print axioms ImproveAudit.views31Charge_mono
#print axioms ImproveAudit.type31Cost_le
#print axioms ImproveAudit.piece31Cost_le
#print axioms ImproveAudit.adequate31_consts
#print axioms ImproveAudit.round31Charge_adequate
#print axioms ImproveAudit.repIdTop31
#print axioms ImproveAudit.piece31Writes_keep
#print axioms ImproveAudit.conv31Writes_sub_type
#print axioms ImproveAudit.type31Writes_sub_piece
#print axioms ImproveAudit.piece31Writes_sub_round
#print axioms ImproveAudit.round31Writes_sub_loop
#print axioms ImproveAudit.conv31Writes_keep
#print axioms ImproveAudit.RepReady31.of_frame
