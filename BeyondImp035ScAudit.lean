module

public import BeyondImp033ScAudit
public import BeyondImp035ConvAudit

namespace BeyondImp035Sc

open BaselineAudit ImproveAudit UDG.Ram Finset BeyondImp033Conv BeyondImp033Sc
  BeyondImp035Conv

section Scatter

public theorem scatter35_spec : Scatter35Spec selWords33 c33Sc 300 := by
  intro n ctx L I p dst row m hn hp st hd0 hIP sel c178 c188 rl cells
  obtain ⟨B, c, sw⟩ := sel
  have hv := st.valid
  obtain ⟨-, -, sl1, sl2, -, -, -, -, -, -, -, -, lB, -, big, room⟩ := c31_lay n dst
  obtain ⟨s28, s29, sl, big29⟩ := seg28_facts n
  have hK := L.pieceStart_add_card_le p
  have cardP : (L.piece p).card ≤ n := by simpa using Finset.card_le_univ (L.piece p)
  have eM : (cs33 L I).length = ss31Cnt L I (L.pieceStart p + (L.piece p).card) := by
    rw [(ss33Cnt_block L hv hIP).2, cs33_length]
  have hMK : (cs33 L I).length ≤ (L.piece p).card := by
    have := ss33Cnt_le L hv hIP (L.piece p).card le_rfl
    omega
  rw [glRows_cells] at cells
  have hD : regionBase n .bfsWork ≤ slotBase74 n dst := by omega
  have hD28 : slotBase74 n dst + n + 1 ≤ segBase n 28 := by omega
  have fitD : slotBase74 n dst + n + 1 < 2 ^ wordWidth 96 n := by omega

  unfold c33Sc
  refine MemSpec.bind (ss31ScSetup_spec (D := slotBase74 n dst) st c178 c188) ?_
  rintro k₁ m₁ ⟨c40, c41, c42, c43, c44, c45, c46, F₁, hk₁⟩
  obtain ⟨sd1, sd2, sd3⟩ := ss31_sd_facts n
  have stat₁ : Ss33Stat L p I B c m₁ := by
    refine ⟨c40, fun j ↦ ?_, sw.frame F₁ fun a h ↦ by omega⟩
    have := j.isLt
    exact holds_frame F₁ (st.member j) (by unfold stVec at sd2 ⊢; omega)
      (by unfold stVec; omega)

  refine MemSpec.bind (ss33Count_spec hv hIP stat₁ c44 c45) ?_
  rintro k₂ m₂ ⟨c47, F₂, hk₂⟩
  have t2 : ∀ {a v : ℕ}, Holds m₁ a v → ¬ (47 ≤ a ∧ a < 58) → a < 2 ^ wordWidth 96 n →
      Holds m₂ a v := fun h wa fa ↦ holds_frame F₂ h fa wa
  have hdr0 : ∀ t, t ≤ (cs33 L I).length →
      Holds m₂ (slotBase74 n dst + t) (glTot row t) := by
    intro t ht
    have h := rl.2.2.1 t (by rw [glRows_length]; exact ht)
    rw [ss31_runsBefore_gl row t ht] at h
    exact t2 (holds_frame F₁ h (by omega) (by omega)) (by omega) (by omega)

  refine MemSpec.bind (ss31ScMove_spec (D := slotBase74 n dst) (M := (cs33 L I).length)
    (K := (L.piece p).card) (T := glTot row (cs33 L I).length)
    (lo := fun g ↦ ((ss31Flat row (cs33 L I).length).getD g (0, 0)).1)
    (hi := fun g ↦ ((ss31Flat row (cs33 L I).length).getD g (0, 0)).2)
    (by omega) hMK (by omega) (t2 c46 (by omega) (by omega)) c47
    (t2 c44 (by omega) (by omega)) (hdr0 _ le_rfl) (fun g hg ↦ ?_)) ?_
  · obtain ⟨-, -, w1, w2⟩ := ss31_oldWords rl g hg
    exact ⟨t2 (holds_frame F₁ w1 (by omega) (by omega)) (by omega) (by omega),
      t2 (holds_frame F₁ w2 (by omega) (by omega)) (by omega) (by omega)⟩
  rintro k₃ m₃ ⟨moved, F₃, hk₃⟩
  have t3 : ∀ {a v : ℕ}, Holds m₂ a v → (a < 59 ∨ 63 ≤ a) → (a < 100 ∨ 105 ≤ a) →
      (a < slotBase74 n dst + (L.piece p).card + 1 ∨
        slotBase74 n dst + (L.piece p).card + 1 + 3 * glTot row (cs33 L I).length ≤ a) →
      a < 2 ^ wordWidth 96 n → Holds m₃ a v := fun h a1 a2 a3 fa ↦
    holds_frame F₃ h fa (by omega)
  have stat₃ : Ss33Stat L p I B c m₃ :=
    (stat₁.frame F₂ fun a h ↦ by omega).frame F₃ fun a h ↦ by omega

  refine MemSpec.mono (ss33Hdr_spec (D := slotBase74 n dst) (row := row) hv hIP hD hD28 fitD stat₃
    (t3 (t2 c46 (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega))
    (t3 c47 (by omega) (by omega) (by omega) (by omega))
    (t3 (t2 c44 (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega))
    (t3 (t2 c45 (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega))
    (fun t ht ↦ t3 (hdr0 t ht) (by omega) (by omega) (by omega) (by omega))) ?_
  rintro k₄ m₄ ⟨hdr, F₄, hk₄⟩
  have eR := ss33_newRunsBefore L hv hIP row
  have hlen := L.pieceRows74_length p (c31Out (cs33 L I) row)
  have eRK : runsBefore (L.pieceRows74 p (c31Out (cs33 L I) row)) (L.piece p).card =
      glTot row (cs33 L I).length := by rw [eR _ le_rfl, ← eM]
  have cntMono : ∀ a b, a ≤ b → ss31Cnt L I a ≤ ss31Cnt L I b := fun a b h ↦
    card_le_card fun u hu ↦ by
      simp only [mem_filter] at hu ⊢; exact ⟨hu.1, by omega⟩
  refine ⟨⟨by rw [hlen], by rw [hlen, eRK]; omega, fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ?_, ?_⟩
  · rw [hlen] at hi
    rw [eR i hi]
    exact hdr i hi
  · have hi' : i < (L.piece p).card := by rwa [hlen] at hi
    rw [hlen, eR i hi'.le, ss33_newRow L I p row hi' hi]
    split_ifs with hm
    · have hsucc := ss31Cnt_succ L I _ (ss31_pos_lt L p hi')
      rw [if_pos hm] at hsucc
      have tlt : ss31Cnt L I (L.pieceStart p + i) < (cs33 L I).length := by
        have := cntMono (L.pieceStart p + i + 1) (L.pieceStart p + (L.piece p).card) (by omega)
        omega
      set t := ss31Cnt L I (L.pieceStart p + i) with ht
      have gm := glTot_mono row (show t + 1 ≤ (cs33 L I).length by omega)
      rw [glTot_succ] at gm
      refine runPairWords_iff.mpr fun j hj ↦ ?_
      have hg : glTot row t + j < glTot row (cs33 L I).length := by omega
      obtain ⟨b1, b2, -, -⟩ := ss31_oldWords rl _ hg
      obtain ⟨w1, w2⟩ := moved _ hg
      have ef := ss31Flat_get row (cs33 L I).length t j tlt hj
      rw [getElem!_pos (row t) j hj] at ef
      rw [ef] at b1 b2 w1 w2
      refine ⟨b1, b2, ?_, ?_⟩
      · have := holds_frame F₄ w1 (by omega) (by omega)
        unfold Holds at this
        rw [show slotBase74 n dst + (L.piece p).card + 1 + 3 * (glTot row t + j) =
          slotBase74 n dst + (L.piece p).card + 1 + 3 * glTot row t + 3 * j by ring] at this
        exact this
      · have := holds_frame F₄ w2 (by omega) (by omega)
        unfold Holds at this
        rw [show slotBase74 n dst + (L.piece p).card + 1 + 3 * (glTot row t + j) + 1 =
          slotBase74 n dst + (L.piece p).card + 1 + 3 * glTot row t + 3 * j + 1 by ring] at this
        exact this
    · trivial
  · intro i hi hW
    unfold c31ScW at hW
    rw [F₄ i hi (by omega), F₃ i hi (by omega), F₂ i hi (by omega), F₁ i hi (by omega)]
  · omega

end Scatter

end BeyondImp035Sc

#print axioms BeyondImp035Sc.scatter35_spec
