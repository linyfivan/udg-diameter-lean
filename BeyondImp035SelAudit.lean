module

public import BeyondImp033SelAudit
public import BeyondImp035ScAudit

namespace BeyondImp035Sel

open BaselineAudit ImproveAudit UDG.Ram Finset BeyondImp033Conv BeyondImp033Sc
  BeyondImp033Route BeyondImp033Sel BeyondImp035Conv BeyondImp035Sc

section Sel

variable {n : ℕ}

public theorem select35_spec : Select35Spec selWords33 c33Sel 450 := by
  intro n ctx L raw j f fi I p src Ssrc rowIn m hn hfi hIP hp st dir rep hsv srcTop srcLeg srcLo
    srcHi list sel c178 c187 c189 c175
  obtain ⟨B, c, sw⟩ := sel
  have hv := st.valid
  have hq : repQ31 ctx raw j f ≤ n := by
    unfold repQ31; simpa using Finset.card_le_univ (univ.image (rep31 ctx raw j f))
  have hM : (cs33 L I).length ≤ n := by
    simpa using (cs33_nodup L I).length_le_card
  have hqM : repQ31 ctx raw j f * (cs33 L I).length ≤ n * n := Nat.mul_le_mul hq hM
  obtain ⟨lP, lL, -, -, -, lR, lTb, -, l32, -, l27, lV, lB, -, big, room⟩ := c31_lay n 0
  obtain ⟨s28, s29, sl, big29⟩ := seg28_facts n
  have hb := word_big n
  have hK := L.pieceStart_add_card_le p
  have cardP : (L.piece p).card ≤ n := by simpa using Finset.card_le_univ (L.piece p)
  have hlen := L.pieceRows74_length p rowIn
  have hcells : (L.piece p).card + 1 ≤ rowListCells (L.pieceRows74 p rowIn) := by
    unfold rowListCells; rw [hlen]; omega
  have eSD : cwSD n (repQ31 ctx raw j f) (cs33 L I).length =
      cwTb n + repQ31 ctx raw j f * (cs33 L I).length := rfl
  have hfb : fi * (2 * n + 1) ≤ 72 * (2 * n + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have cqfit : repIdBase31 n fi + 2 * n < 2 ^ wordWidth 96 n := by
    unfold repIdBase31 lay31RepIdArr lay31RepId segBase; omega
  obtain ⟨dN0, -, dS0, -, dB⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have dS : Holds m 195 (seg n) := dS0
  have dP : Holds m 235 (regionBase n .piece) := dB .piece
  have dL : Holds m 236 (regionBase n .leg) := dB .leg
  have d214 : Holds m 214 (lay31RepTab n) := dir.2.2.2.1
  have cq := rep.2.2.1
  obtain ⟨sd1, sd2, sd3⟩ := ss31_sd_facts n
  have sdv : regionBase n .staticData = 3 * seg n := by simp [regionBase, segBase, Region74.index]

  unfold c33Sel
  refine MemSpec.bind (ss31SelSetup_spec st c178) ?_
  rintro k₁ m₁ ⟨c40, c41, c42, c43, c44, c45, F₁, hk₁⟩
  have stat₁ : Ss33Stat L p I B c m₁ := by
    refine ⟨c40, fun j ↦ ?_, sw.frame F₁ fun a h ↦ by omega⟩
    have := j.isLt
    exact holds_frame F₁ (st.member j) (by unfold stVec at sd2 ⊢; omega)
      (by unfold stVec; omega)

  refine MemSpec.bind (ss33Count_spec hv hIP stat₁ c44 c45) ?_
  rintro k₂ m₂ ⟨c47, F₂, hk₂⟩
  have t12 : ∀ {a v : ℕ}, Holds m a v → ¬ (40 ≤ a ∧ a < 60) → a < 2 ^ wordWidth 96 n →
      Holds m₂ a v := fun h wa fa ↦
    holds_frame F₂ (holds_frame F₁ h fa wa) fa (by omega)

  refine MemSpec.bind (ss31SelAddr_spec hfi hq hM c47 (holds_frame F₂ c44 (by omega) (by omega))
    (holds_frame F₂ c45 (by omega) (by omega)) (t12 c175 (by decide) (by omega))
    (t12 c187 (by decide) (by omega)) (t12 c189 (by decide) (by omega))
    (t12 dN (by decide) (by omega)) (t12 dS (by decide) (by omega))
    (t12 d214 (by decide) (by omega)) (t12 dP (by decide) (by omega))
    (t12 dL (by decide) (by omega))
    (t12 cq (by unfold repIdBase31 lay31RepIdArr lay31RepId segBase; omega) cqfit)) ?_
  rintro k₃ m₃ ⟨c31, p256, p264, p265, p270, p271, p276, c48, c49, c67, c65, c73, c71, F₃, hk₃⟩
  have st₃ : Ss33Stat L p I B c m₃ :=
    (stat₁.frame F₂ fun a h ↦ by omega).frame F₃ fun a h ↦ by omega
  have offSrc : ∀ i, regionBase n src ≤ i → i < regionBase n src + seg n →
      ¬ (40 ≤ i ∧ i < 60) ∧ ¬ (47 ≤ i ∧ i < 58) ∧
      ¬ (i = 31 ∨ (48 ≤ i ∧ i < 90) ∨ (256 ≤ i ∧ i < 277)) ∧
      ¬ ss31SelW n (regionBase n .leg) (cwSD n (repQ31 ctx raw j f) (cs33 L I).length) i := by
    intro i h1 h2
    refine ⟨by omega, by omega, by omega, ?_⟩
    unfold ss31SelW
    rw [eSD, lTb]
    rcases srcLeg with h | h <;> omega
  have list₃ : RowList74 m₃ Ssrc (L.pieceRows74 p rowIn) :=
    rowList_frame F₃ (rowList_frame F₂ (rowList_frame F₁ list fun i a b ↦ (offSrc i (by omega)
      (by omega)).1) fun i a b ↦ (offSrc i (by omega) (by omega)).2.1)
      fun i a b ↦ (offSrc i (by omega) (by omega)).2.2.1

  refine MemSpec.mono (ss33SelScan_spec (LG := regionBase n .leg)
    (SD := cwSD n (repQ31 ctx raw j f) (cs33 L I).length) hv hIP st₃ c71 list₃
    (by omega) (by rw [eSD, lTb]; omega) (by omega) (by rw [eSD, lTb]; omega) (by omega)
    (by rw [eSD, lTb]; omega) (by omega) (by omega) (by rw [eSD, lTb]; omega)
    (fun i hi ↦ (offSrc (Ssrc + i) (by omega) (by omega)).2.2.2) c48 c49 c67 c65 c73) ?_
  rintro k₄ m₄ ⟨ent, F₄, hk₄⟩
  have Fall : FrameOn (fun a ↦ (40 ≤ a ∧ a < 60) ∨ (47 ≤ a ∧ a < 58) ∨
      (a = 31 ∨ (48 ≤ a ∧ a < 90) ∨ (256 ≤ a ∧ a < 277)) ∨
      ss31SelW n (regionBase n .leg) (cwSD n (repQ31 ctx raw j f) (cs33 L I).length) a)
      m m₄ :=
    (((F₁.mono fun i h ↦ Or.inl h).trans (F₂.mono fun i h ↦ Or.inr (Or.inl h))).trans
      (F₃.mono fun i h ↦ Or.inr (Or.inr (Or.inl h)))).trans
      (F₄.mono fun i h ↦ Or.inr (Or.inr (Or.inr h)))
  have t4 : ∀ {a v : ℕ}, Holds m₃ a v → ¬ ss31SelW n (regionBase n .leg)
      (cwSD n (repQ31 ctx raw j f) (cs33 L I).length) a →
      a < 2 ^ wordWidth 96 n → Holds m₄ a v := fun h wa fa ↦ holds_frame F₄ h fa wa
  have sw4 : ∀ a, (a = 31 ∨ (256 ≤ a ∧ a < 277)) → ¬ ss31SelW n (regionBase n .leg)
      (cwSD n (repQ31 ctx raw j f) (cs33 L I).length) a := by
    intro a h; unfold ss31SelW; rw [eSD, lTb]; omega
  refine ⟨fun t ↦ if h : t < (cs33 L I).length then
      ss31Ptr L p rowIn Ssrc (cs33 L I)[t] else 0,
    t4 c31 (sw4 _ (by omega)) (by omega), fun t ht ↦ (ent t ht).1, fun t ht ↦ ?_,
    t4 p256 (sw4 _ (by omega)) (by omega), t4 p264 (sw4 _ (by omega)) (by omega),
    t4 p265 (sw4 _ (by omega)) (by omega), t4 p270 (sw4 _ (by omega)) (by omega),
    t4 p271 (sw4 _ (by omega)) (by omega), t4 p276 (sw4 _ (by omega)) (by omega), ?_, by omega⟩
  · obtain ⟨-, e2, e3⟩ := ent t ht
    obtain ⟨rp, rb⟩ := ss33_src_row hv hIP list ht
    simp only [ht, ↓reduceDIte]
    have plo : Ssrc ≤ ss31Ptr L p rowIn Ssrc (cs33 L I)[t] := by unfold ss31Ptr; omega
    refine ⟨e2, e3, cw_rpw_frame Fall rp (fun i a b ↦ by
        obtain ⟨n1, n2, n3, n4⟩ := offSrc i (by omega) (by omega)
        rintro (h | h | h | h)
        exacts [n1 h, n2 h, n3 h, n4 h]) (by omega), by omega, by omega⟩
  · refine Fall.mono fun i h ↦ ?_
    unfold c31SelW
    unfold ss31SelW at h
    rw [eSD, lTb] at h
    rw [lR]
    unfold cstackBase segBase
    omega

end Sel

section Closed

public theorem maskedConv35_words :
    MaskedConvSpec35 selWords33 (conv31Full c33Sel c33Sc) (c31Const 450 300) :=
  maskedConv35_spec_of select35_spec scatter35_spec

end Closed

end BeyondImp035Sel

#print axioms BeyondImp035Sel.select35_spec
#print axioms BeyondImp035Sel.maskedConv35_words
