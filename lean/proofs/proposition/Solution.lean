import Mathlib
import Target


abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def adv (n : ℕ) (hn : 0 < n) (i : Fin n) (s : ℕ) : Fin n := ⟨(i.val + s) % n, Nat.mod_lt _ hn⟩

def gc (n : ℕ) (hn : 0 < n) (b : Fin 2) (w : Fin n → Fin 2) (p : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n =>
    w i = b ∧ w (adv n hn i (p.val + 1)) = b ∧
      ∀ t : Fin n, t.val < p.val → w (adv n hn i (t.val + 1)) ≠ b).card

def mp {d : ℕ} (A : Fin 2 → Mat d) (w : List (Fin 2)) : Mat d := (w.map A).prod

def word {n : ℕ} (w : Fin n → Fin 2) : List (Fin 2) := List.ofFn w

def pfx {d : ℕ} (n : ℕ) (A : Fin 2 → Mat d) (w : Fin n → Fin 2) (k : ℕ) : Mat d :=
  mp A ((word w).take k)

def cnt (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (k : ℕ) : ℕ :=
  ((word w).take k).count b

lemma adv_val (n : ℕ) (hn : 0 < n) (i : Fin n) (s : ℕ) : (adv n hn i s).val = (i.val + s) % n := rfl

lemma adv_add (n : ℕ) (hn : 0 < n) (i : Fin n) (s t : ℕ) :
    adv n hn (adv n hn i s) t = adv n hn i (s + t) := by
  apply Fin.ext
  simp only [adv_val, Nat.mod_add_mod]
  congr 1; omega

lemma adv_zero (n : ℕ) (hn : 0 < n) (i : Fin n) : adv n hn i 0 = i := by
  apply Fin.ext
  simp [adv_val, Nat.mod_eq_of_lt i.isLt]

lemma adv_n (n : ℕ) (hn : 0 < n) (i : Fin n) : adv n hn i n = i := by
  apply Fin.ext
  simp [adv_val, Nat.mod_eq_of_lt i.isLt]

lemma adv_of_lt (n : ℕ) (hn : 0 < n) (i : Fin n) (s : ℕ) (h : i.val + s < n) :
    (adv n hn i s).val = i.val + s := by
  simp [adv_val, Nat.mod_eq_of_lt h]

lemma word_length {n : ℕ} (w : Fin n → Fin 2) : (word w).length = n := List.length_ofFn

lemma word_get {n : ℕ} (w : Fin n → Fin 2) (k : ℕ) (hk : k < n) : (word w)[k]'(by simpa [word_length]) = w ⟨k, hk⟩ := by
  simp [word]

lemma word_rotate {n : ℕ} (hn : 0 < n) (w : Fin n → Fin 2) (i : Fin n) :
    (word w).rotate i.val = word (n := n) (fun k => w (adv n hn i k.val)) := by
  apply List.ext_getElem
  · simp [word_length]
  · intro k h1 h2
    have hk : k < n := by simpa [word_length] using h2
    rw [List.getElem_rotate]
    simp only [word_length]
    show (word w).get ⟨(k + ↑i) % n, _⟩ = (word (n := n) fun k => w (adv n hn i ↑k)).get ⟨k, _⟩
    simp only [word, List.get_ofFn]
    congr 1
    apply Fin.ext
    simp [adv_val, Nat.add_comm]

lemma mp_append {d : ℕ} (A : Fin 2 → Mat d) (u v : List (Fin 2)) : mp A (u ++ v) = mp A u * mp A v := by
  simp [mp]

lemma mp_cons {d : ℕ} (A : Fin 2 → Mat d) (a : Fin 2) (u : List (Fin 2)) : mp A (a :: u) = A a * mp A u := by
  simp [mp]

lemma mp_nil {d : ℕ} (A : Fin 2 → Mat d) : mp A [] = 1 := by simp [mp]

lemma mp_replicate {d : ℕ} (A : Fin 2 → Mat d) (a : Fin 2) (k : ℕ) : mp A (List.replicate k a) = (A a) ^ k := by
  simp [mp]

lemma trace_mp_rotate {d : ℕ} (A : Fin 2 → Mat d) (w : List (Fin 2)) (k : ℕ) :
    Matrix.trace (mp A (w.rotate k)) = Matrix.trace (mp A w) := by
  rw [List.rotate_eq_drop_append_take_mod, mp_append, Matrix.trace_mul_comm, ← mp_append,
    List.take_append_drop]

lemma pfx_zero {d : ℕ} (n : ℕ) (A : Fin 2 → Mat d) (w : Fin n → Fin 2) : pfx n A w 0 = 1 := by
  simp [pfx, mp_nil]

lemma pfx_full {d : ℕ} (n : ℕ) (A : Fin 2 → Mat d) (w : Fin n → Fin 2) :
    pfx n A w n = (List.ofFn fun k => A (w k)).prod := by
  unfold pfx
  unfold word
  rw [List.take_of_length_le (by simp)]
  simp [mp, List.map_ofFn, Function.comp_def]

lemma pfx_succ {d : ℕ} (n : ℕ) (A : Fin 2 → Mat d) (w : Fin n → Fin 2) (k : ℕ) (hk : k < n) :
    pfx n A w (k + 1) = pfx n A w k * A (w ⟨k, hk⟩) := by
  unfold pfx
  rw [List.take_add_one]
  have : (word w)[k]? = some (w ⟨k, hk⟩) := by
    rw [List.getElem?_eq_getElem (by simpa [word_length] using hk)]
    rw [word_get]
  rw [this]
  simp [mp]

lemma cnt_zero (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) : cnt n b w 0 = 0 := by simp [cnt]

lemma cnt_succ (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (k : ℕ) (hk : k < n) :
    cnt n b w (k + 1) = cnt n b w k + (if w ⟨k, hk⟩ = b then 1 else 0) := by
  unfold cnt
  rw [List.take_add_one]
  have : (word w)[k]? = some (w ⟨k, hk⟩) := by
    rw [List.getElem?_eq_getElem (by simpa [word_length] using hk)]
    rw [word_get]
  rw [this]
  simp only [Option.toList_some, List.count_append, List.count_singleton]
  congr 1
  by_cases h : w ⟨k, hk⟩ = b
  · simp [h]
  · simp [h]

lemma cnt_mono (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) {k k' : ℕ} (h : k ≤ k') :
    cnt n b w k ≤ cnt n b w k' := by
  unfold cnt
  have : (word w).take k <+: (word w).take k' := by
    rw [show k = min k k' by omega, ← List.take_take]
    exact List.take_prefix _ _
  exact this.sublist.count_le _

lemma cnt_full (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) :
    cnt n b w n = ((Finset.univ.filter fun i : Fin n => w i = b).card) := by
  unfold cnt
  unfold word
  rw [List.take_of_length_le (by simp)]
  rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map]
  rw [Finset.card_filter, Fin.sum_univ_def, List.countP_eq_length_filter]
  simp [Function.comp_def, eq_comm]
  induction (List.finRange n) with
  | nil => simp
  | cons a l ih =>
    by_cases h : w a = b
    · simp [h, ih]; omega
    · simp [h, ih, Ne.symm h]


lemma cnt_le (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (k : ℕ) : cnt n b w k ≤ k := by
  induction k with
  | zero => simp [cnt_zero]
  | succ k ih =>
    by_cases hk : k < n
    · rw [cnt_succ n b w k hk]; split_ifs <;> omega
    · have h1 : cnt n b w (k + 1) = cnt n b w n := by
        show List.count b _ = List.count b _
        rw [List.take_of_length_le (show (word w).length ≤ k + 1 by simp [word_length]; omega),
          List.take_of_length_le (show (word w).length ≤ n by simp [word_length])]
      have h2 : cnt n b w k = cnt n b w n := by
        show List.count b _ = List.count b _
        rw [List.take_of_length_le (show (word w).length ≤ k by simp [word_length]; omega),
          List.take_of_length_le (show (word w).length ≤ n by simp [word_length])]
      omega

lemma cnt_n_succ (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) : cnt n b w (n + 1) = cnt n b w n := by
  unfold cnt; rw [List.take_of_length_le (by simp [word_length]), List.take_of_length_le (by simp [word_length])]

lemma cnt_le_n (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (k : ℕ) : cnt n b w k ≤ cnt n b w n := by
  by_cases h : k ≤ n
  · exact cnt_mono n b w h
  · have h1 : cnt n b w k = cnt n b w n := by
      show List.count b _ = List.count b _
      rw [List.take_of_length_le (show (word w).length ≤ k by simp [word_length]; omega),
        List.take_of_length_le (show (word w).length ≤ n by simp [word_length])]
    omega

open Classical in
noncomputable def pos (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (m : ℕ) : ℕ :=
  if h : ∃ k, m < cnt n b w (k + 1) then Nat.find h else 0

lemma pos_lt (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (m : ℕ) (hm : m < cnt n b w n) :
    pos n b w m < n := by
  have hex : ∃ k, m < cnt n b w (k + 1) := ⟨n, by rw [cnt_n_succ]; exact hm⟩
  unfold pos
  rw [dite_eq_left hex]
  have hs := Nat.find_spec hex
  have hn1 : 1 ≤ n := by
    have := cnt_le n b w n; omega
  have hmin : Nat.find hex ≤ n - 1 := Nat.find_min' hex (show m < cnt n b w (n - 1 + 1) by rw [show n - 1 + 1 = n by omega]; exact hm)
  omega

lemma cnt_step_le (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (k : ℕ) :
    cnt n b w (k + 1) ≤ cnt n b w k + 1 := by
  by_cases hk : k < n
  · rw [cnt_succ n b w k hk]; split_ifs <;> omega
  · have h1 : cnt n b w k = cnt n b w n := by
      show List.count b _ = List.count b _
      rw [List.take_of_length_le (show (word w).length ≤ k by simp [word_length]; omega),
        List.take_of_length_le (show (word w).length ≤ n by simp [word_length])]
    have h2 : cnt n b w (k + 1) = cnt n b w n := by
      show List.count b _ = List.count b _
      rw [List.take_of_length_le (show (word w).length ≤ k + 1 by simp [word_length]; omega),
        List.take_of_length_le (show (word w).length ≤ n by simp [word_length])]
    omega

lemma pos_spec (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (m : ℕ) (hm : m < cnt n b w n) :
    cnt n b w (pos n b w m) = m ∧ cnt n b w (pos n b w m + 1) = m + 1 ∧
      ∀ h : pos n b w m < n, w ⟨pos n b w m, h⟩ = b := by
  have hex : ∃ k, m < cnt n b w (k + 1) := ⟨n, by rw [cnt_n_succ]; exact hm⟩
  have hp : pos n b w m = Nat.find hex := by unfold pos; rw [dite_eq_left hex]
  rw [hp]
  have hs := Nat.find_spec hex
  have hprev : cnt n b w (Nat.find hex) ≤ m := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, cnt_zero]; omega
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
      omega
  have hstep := cnt_step_le n b w (Nat.find hex)
  have h1 : cnt n b w (Nat.find hex) = m := by omega
  have h2 : cnt n b w (Nat.find hex + 1) = m + 1 := by omega
  refine ⟨h1, h2, ?_⟩
  intro hlt
  have := cnt_succ n b w (Nat.find hex) hlt
  rw [h1, h2] at this
  by_contra hne
  rw [ite_eq_right hne] at this
  omega


lemma pos_eq_of (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (k : ℕ) (hk : k < n) (hw : w ⟨k, hk⟩ = b) :
    pos n b w (cnt n b w k) = k := by
  have hc := cnt_succ n b w k hk
  rw [ite_eq_left hw] at hc
  have hm : cnt n b w k < cnt n b w n := by
    have := cnt_le_n n b w (k + 1); omega
  have hex : ∃ k', cnt n b w k < cnt n b w (k' + 1) := ⟨n, by rw [cnt_n_succ]; exact hm⟩
  have hp : pos n b w (cnt n b w k) = Nat.find hex := by unfold pos; rw [dite_eq_left hex]
  rw [hp]
  apply le_antisymm
  · exact Nat.find_min' hex (by omega)
  · by_contra hlt
    push Not at hlt
    have hs := Nat.find_spec hex
    have hmono : cnt n b w (Nat.find hex + 1) ≤ cnt n b w k := cnt_mono n b w (by omega)
    omega

lemma pos_mono (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (m m' : ℕ) (hmm : m < m') (hm' : m' < cnt n b w n) :
    pos n b w m < pos n b w m' := by
  have hm : m < cnt n b w n := by omega
  obtain ⟨h1a, h1b, h1c⟩ := pos_spec n b w m' hm'
  have hlt := pos_lt n b w m' hm'
  have hex : ∃ k', m < cnt n b w (k' + 1) := ⟨n, by rw [cnt_n_succ]; exact hm⟩
  have hp : pos n b w m = Nat.find hex := by unfold pos; rw [dite_eq_left hex]
  rw [hp]
  have hpos : 0 < pos n b w m' := by
    by_contra h
    have h0 : pos n b w m' = 0 := by omega
    rw [h0, cnt_zero] at h1a
    omega
  have : Nat.find hex ≤ pos n b w m' - 1 := Nat.find_min' hex (by
    rw [show pos n b w m' - 1 + 1 = pos n b w m' by omega]
    omega)
  omega


lemma no_b_between (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (m t : ℕ)
    (hm1 : m + 1 < cnt n b w n) (ht : pos n b w m < t) (ht2 : t < pos n b w (m + 1))
    (htn : t < n) : w ⟨t, htn⟩ ≠ b := by
  intro hwb
  have := pos_eq_of n b w t htn hwb
  have hs := pos_spec n b w m (by omega)
  -- cnt at t is at least cnt (pos m + 1) = m+1
  have hge : m + 1 ≤ cnt n b w t := by
    rw [← hs.2.1]; exact cnt_mono n b w (by omega)
  have hle : cnt n b w t < m + 1 := by
    -- pos (cnt t) = t < pos (m+1), so cnt t < m+1
    by_contra hcon
    push Not at hcon
    rcases Nat.eq_or_lt_of_le hcon with heq | hlt
    · rw [← heq] at this
      omega
    · have := pos_mono n b w (m + 1) (cnt n b w t) hlt (by
        have := cnt_succ n b w t htn
        rw [ite_eq_left hwb] at this
        have := cnt_le_n n b w (t + 1)
        omega)
      omega
  omega


lemma adv_val_eq (n : ℕ) (hn : 0 < n) (i : Fin n) (s : ℕ) (hs : s ≤ n) :
    (adv n hn i s).val = if i.val + s < n then i.val + s else i.val + s - n := by
  rw [adv_val]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma exists_index (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (k : ℕ) (hk : k < n) (hw : w ⟨k, hk⟩ = b) :
    ∃ m, m < cnt n b w n ∧ pos n b w m = k :=
  ⟨cnt n b w k, by
    have hc := cnt_succ n b w k hk
    rw [ite_eq_left hw] at hc
    have := cnt_le_n n b w (k + 1)
    omega, pos_eq_of n b w k hk hw⟩

lemma pos_zero (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (hn : 0 < n) (h0 : w ⟨0, hn⟩ = b) : pos n b w 0 = 0 := by
  have := pos_eq_of n b w 0 hn h0
  rwa [cnt_zero] at this


noncomputable def gl (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (m : ℕ) : ℕ :=
  if m + 1 < cnt n b w n then pos n b w (m + 1) - pos n b w m - 1
  else pos n b w 0 + n - pos n b w m - 1

lemma pos_lt_pos_succ (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (m : ℕ) (hm : m + 1 < cnt n b w n) :
    pos n b w m < pos n b w (m + 1) := pos_mono n b w m (m + 1) (by omega) hm

lemma pos_succ_le (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (m : ℕ) (hm : m + 1 < cnt n b w n) :
    pos n b w m + 1 ≤ pos n b w (m + 1) := by
  have := pos_lt_pos_succ n b w m hm; omega

lemma gap_char (n : ℕ) (hn : 0 < n) (b : Fin 2) (w : Fin n → Fin 2)
    (hw0 : w ⟨0, hn⟩ = b) (i : Fin n) (p : Fin n) :
    (w i = b ∧ w (adv n hn i (p.val + 1)) = b ∧
      ∀ t : Fin n, t.val < p.val → w (adv n hn i (t.val + 1)) ≠ b) ↔
    (∃ m, m < cnt n b w n ∧ pos n b w m = i.val ∧ gl n b w m = p.val) := by
  have hp0 := pos_zero n b w hn hw0
  have hpv : p.val < n := p.isLt
  have hN : 0 < cnt n b w n := by
    have hc := cnt_succ n b w 0 hn
    have hw0' : w ⟨0, hn⟩ = b := hw0
    rw [ite_eq_left hw0', cnt_zero] at hc
    have := cnt_le_n n b w 1
    simp only [zero_add] at hc
    omega
  constructor
  · rintro ⟨hib, hnb, hmid⟩
    obtain ⟨m, hm, hpos⟩ := exists_index n b w i.val i.isLt hib
    refine ⟨m, hm, hpos, ?_⟩
    have hadv := adv_val_eq n hn i (p.val + 1) (by omega)
    by_cases hlt : i.val + (p.val + 1) < n
    · rw [ite_eq_left hlt] at hadv
      have hnextb : w ⟨i.val + (p.val + 1), hlt⟩ = b := by
        rw [← hnb]; congr 1; exact Fin.ext hadv.symm
      obtain ⟨m', hm', hpos'⟩ := exists_index n b w _ hlt hnextb
      have hmm' : m < m' := by
        by_contra hcon
        push Not at hcon
        rcases Nat.eq_or_lt_of_le hcon with heq | hlt2
        · rw [← heq] at hpos; omega
        · have := pos_mono n b w m' m hlt2 hm
          omega
      -- no b strictly between i and i + p + 1
      have hbetween : ∀ t, i.val < t → t < i.val + (p.val + 1) → ∀ ht : t < n, w ⟨t, ht⟩ ≠ b := by
        intro t h1 h2 ht hwb
        have htn : t - i.val - 1 < n := by omega
        have := hmid ⟨t - i.val - 1, htn⟩ (by simp; omega)
        apply this
        have ha := adv_val_eq n hn i (t - i.val - 1 + 1) (by omega)
        rw [ite_eq_left (by omega)] at ha
        convert hwb using 2
        apply Fin.ext
        simp only [ha]
        omega
      have hm1 : m + 1 = m' := by
        by_contra hne
        have hlt2 : m + 1 < m' := by omega
        have hm1N : m + 1 < cnt n b w n := by omega
        have hmono := pos_mono n b w (m + 1) m' hlt2 hm'
        have hgt : pos n b w m < pos n b w (m + 1) := pos_lt_pos_succ n b w m hm1N
        have hspec := pos_spec n b w (m + 1) hm1N
        have hltn := pos_lt n b w (m + 1) hm1N
        have hb := hspec.2.2 hltn
        have := hbetween (pos n b w (m + 1)) (by omega) (by omega) hltn hb
        exact this
      have hm1N : m + 1 < cnt n b w n := by omega
      unfold gl
      rw [ite_eq_left hm1N, hm1, hpos', hpos]
      omega
    · -- wrap
      rw [ite_eq_right hlt] at hadv
      have hwraplt : i.val + (p.val + 1) - n < n := by omega
      have hnextb : w ⟨i.val + (p.val + 1) - n, hwraplt⟩ = b := by
        rw [← hnb]; congr 1; exact Fin.ext hadv.symm
      -- wrapped position is before i, and is 0? not necessarily. It is a b before i.
      -- Since no wrap happens unless i + p + 1 ≥ n, the next b is the first b, position 0,
      -- and everything after i is not b, and everything before the wrapped position isn't... 
      -- The wrapped position is ≤ p, and positions 0..wrapped-1? Let's show wrapped = 0.
      -- positions strictly between i and finish: t = i+1 .. n-1 correspond to steps 1 .. n-1-i ≤ p.
      have hafter : ∀ t, i.val < t → ∀ ht : t < n, w ⟨t, ht⟩ ≠ b := by
        intro t h1 h2 hwb
        have htn : t - i.val - 1 < n := by omega
        have := hmid ⟨t - i.val - 1, htn⟩ (by simp; omega)
        apply this
        have ha := adv_val_eq n hn i (t - i.val - 1 + 1) (by omega)
        rw [ite_eq_left (by omega)] at ha
        convert hwb using 2
        apply Fin.ext
        simp only [ha]
        omega
      -- positions 0 .. wrapped-1 are reached by steps n - i .. 
      have hbefore : ∀ t, t < i.val + (p.val + 1) - n → ∀ ht : t < n, w ⟨t, ht⟩ ≠ b := by
        intro t h1 ht hwb
        have hstep : n - i.val + t < p.val + 1 := by omega
        have htn : n - i.val + t - 1 < n := by omega
        have := hmid ⟨n - i.val + t - 1, htn⟩ (by simp; omega)
        apply this
        have ha := adv_val_eq n hn i (n - i.val + t - 1 + 1) (by omega)
        rw [ite_eq_right (by omega)] at ha
        convert hwb using 2
        apply Fin.ext
        simp only [ha]
        omega
      have hwrap0 : i.val + (p.val + 1) - n = 0 := by
        by_contra hne
        have := hbefore 0 (by omega) hn hw0
        exact this
      -- m is the last index
      have hlast : ¬ m + 1 < cnt n b w n := by
        intro hml
        have hgt := pos_lt_pos_succ n b w m hml
        have hsp := pos_spec n b w (m + 1) hml
        have hltn := pos_lt n b w (m + 1) hml
        have hb := hsp.2.2 hltn
        exact hafter _ (by omega) hltn hb
      unfold gl
      rw [ite_eq_right hlast, hp0, hpos]
      omega
  · rintro ⟨m, hm, hpos, hgl⟩
    have hsp := pos_spec n b w m hm
    have hltn := pos_lt n b w m hm
    have hib : w i = b := by
      have := hsp.2.2 hltn
      convert this using 2
      exact Fin.ext hpos.symm
    unfold gl at hgl
    by_cases hml : m + 1 < cnt n b w n
    · rw [ite_eq_left hml] at hgl
      have hgt := pos_lt_pos_succ n b w m hml
      have hsp1 := pos_spec n b w (m + 1) hml
      have hltn1 := pos_lt n b w (m + 1) hml
      have hb1 := hsp1.2.2 hltn1
      have hnowrap : i.val + (p.val + 1) = pos n b w (m + 1) := by omega
      refine ⟨hib, ?_, ?_⟩
      · have ha := adv_val_eq n hn i (p.val + 1) (by omega)
        rw [ite_eq_left (by omega)] at ha
        convert hb1 using 2
        apply Fin.ext
        simp only [ha]
        omega
      · intro t ht hwb
        have htn : i.val + (t.val + 1) < n := by omega
        have ha := adv_val_eq n hn i (t.val + 1) (by omega)
        rw [ite_eq_left (by omega)] at ha
        have hne := no_b_between n b w m (i.val + (t.val + 1)) hml (by omega) (by omega) htn
        apply hne
        convert hwb using 2
        apply Fin.ext
        simp only [ha]
    · rw [ite_eq_right hml] at hgl
      rw [hp0] at hgl
      -- p.val = n - i - 1, so i + p + 1 = n, wraps to 0
      have hsum : i.val + (p.val + 1) = n := by
        have := pos_lt n b w m hm
        omega
      refine ⟨hib, ?_, ?_⟩
      · have ha := adv_val_eq n hn i (p.val + 1) (by omega)
        rw [ite_eq_right (by omega)] at ha
        convert hw0 using 2
        apply Fin.ext
        simp only [ha]
        omega
      · intro t ht hwb
        have htn : i.val + (t.val + 1) < n := by omega
        have ha := adv_val_eq n hn i (t.val + 1) (by omega)
        rw [ite_eq_left (by omega)] at ha
        -- position i + t + 1 is after pos m and before n, and m is last, so no b there
        have hpos_after : ∀ k, k < n → pos n b w m < k → ∀ hk' : k < n, w ⟨k, hk'⟩ ≠ b := by
          intro k hk hgt hk' hbk
          obtain ⟨m', hm', hpos'⟩ := exists_index n b w k hk hbk
          have : m < m' := by
            by_contra hcon
            push Not at hcon
            rcases Nat.eq_or_lt_of_le hcon with heq | hlt2
            · rw [heq] at hpos'; omega
            · have := pos_mono n b w m' m hlt2 hm
              omega
          omega
        apply hpos_after (i.val + (t.val + 1)) htn (by omega) htn
        convert hwb using 2
        apply Fin.ext
        simp only [ha]


lemma gc_eq_card (n : ℕ) (hn : 0 < n) (b : Fin 2) (w : Fin n → Fin 2)
    (hw0 : w ⟨0, hn⟩ = b) (p : Fin n) :
    gc n hn b w p = ((Finset.range (cnt n b w n)).filter fun m => gl n b w m = p.val).card := by
  classical
  unfold gc
  symm
  apply Finset.card_bij (fun m hm => (⟨pos n b w m, pos_lt n b w m (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)⟩ : Fin n))
  · intro m hm
    have hm' := hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [gap_char n hn b w hw0]
    exact ⟨m, hm.1, rfl, hm.2⟩
  · intro m1 h1 m2 h2 heq
    simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
    have l1 := pos_lt n b w m1 h1.1
    have l2 := pos_lt n b w m2 h2.1
    have := congrArg Fin.val heq
    simp only at this
    -- pos injective
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := pos_mono n b w m1 m2 h h2.1; omega
    · have := pos_mono n b w m2 m1 h h1.1; omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [gap_char n hn b w hw0] at hi
    obtain ⟨m, hm, hpos, hgl⟩ := hi
    refine ⟨m, ?_, ?_⟩
    · simp [hm, hgl]
    · apply Fin.ext
      simpa using hpos

lemma gl_lt (n : ℕ) (hn : 0 < n) (b : Fin 2) (w : Fin n → Fin 2) (m : ℕ) (hm : m < cnt n b w n) :
    gl n b w m < n := by
  have hpm := pos_lt n b w m hm
  unfold gl
  split_ifs with h
  · have := pos_lt n b w (m + 1) h
    omega
  · have h0 : pos n b w 0 ≤ pos n b w m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0]
      · exact le_of_lt (pos_mono n b w 0 m h0 hm)
    have := pos_lt n b w 0 (by omega)
    omega

lemma prod_gc (n : ℕ) (hn : 0 < n) (b : Fin 2) (w : Fin n → Fin 2)
    (hw0 : w ⟨0, hn⟩ = b) (x : Fin n → ℂ) :
    ∏ p : Fin n, (x p) ^ (gc n hn b w p) =
      ∏ m ∈ Finset.range (cnt n b w n), x ⟨gl n b w m % n, Nat.mod_lt _ hn⟩ := by
  classical
  simp_rw [gc_eq_card n hn b w hw0]
  simp_rw [← Finset.prod_const (b := x _)]
  rw [Finset.prod_comm' (s := Finset.univ) (t := fun p => (Finset.range (cnt n b w n)).filter fun m => gl n b w m = p.val)
    (t' := Finset.range (cnt n b w n)) (s' := fun m => Finset.univ.filter fun p : Fin n => gl n b w m = p.val)]
  · apply Finset.prod_congr rfl
    intro m hm
    rw [Finset.prod_filter]
    rw [Finset.prod_eq_single (⟨gl n b w m % n, Nat.mod_lt _ hn⟩ : Fin n)]
    · rw [ite_eq_left]
      show gl n b w m = gl n b w m % n
      rw [Nat.mod_eq_of_lt (gl_lt n hn b w m (Finset.mem_range.mp hm))]
    · intro q _ hq
      rw [ite_eq_right]
      intro h
      apply hq
      apply Fin.ext
      show ↑q = gl n b w m % n
      rw [Nat.mod_eq_of_lt (gl_lt n hn b w m (Finset.mem_range.mp hm))]
      exact h.symm
    · simp
  · intro p m
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_range, true_and]
    tauto


lemma sandwich {d : ℕ} (B M : Mat d) (i j : Fin d) (scale : ℂ)
    (hB : ∀ r s, B r s = if r = i ∧ s = j then scale else 0) :
    B * M * B = (scale * M j i) • B := by
  have hBeq : B = Matrix.single i j scale := by
    ext r s
    rw [hB, Matrix.single_apply]
    by_cases h1 : r = i <;> by_cases h2 : s = j <;> simp_all [eq_comm]
  rw [hBeq, Matrix.single_mul_mul_single]
  ext r s
  rw [Matrix.smul_apply, Matrix.single_apply]
  by_cases h : r = i ∧ s = j
  · simp [h]
  · have h' : ¬(i = r ∧ j = s) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
    rw [Matrix.single_apply]
    simp [h']

lemma trace_single_mul {d : ℕ} (M : Mat d) (i j : Fin d) (scale : ℂ) :
    Matrix.trace (Matrix.single i j scale * M) = scale * M j i := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_comm]
  simp [ite_and]

lemma trace_B_mul {d : ℕ} (B M : Mat d) (i j : Fin d) (scale : ℂ)
    (hB : ∀ r s, B r s = if r = i ∧ s = j then scale else 0) :
    Matrix.trace (B * M) = scale * M j i := by
  have hBeq : B = Matrix.single i j scale := by
    ext r s
    rw [hB, Matrix.single_apply]
    by_cases h1 : r = i <;> by_cases h2 : s = j <;> simp_all [eq_comm]
  rw [hBeq, trace_single_mul]

-- runs of letters
lemma count_take_le_count (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (k : ℕ) :
    cnt n b w k ≤ cnt n b w n := cnt_le_n n b w k

-- the prefix between consecutive b's consists of the other letter

lemma other_letter (b a : Fin 2) (h : a ≠ b) : ∀ c : Fin 2, c ≠ b → c = a := by
  revert h; fin_cases b <;> fin_cases a <;> decide

lemma seg_replicate (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (a : Fin 2)
    (hother : ∀ c : Fin 2, c ≠ b → c = a) (s L : ℕ) (hsL : s + 1 + L ≤ n)
    (hno : ∀ t, s < t → t < s + 1 + L → ∀ ht : t < n, w ⟨t, ht⟩ ≠ b) :
    ((word w).drop (s + 1)).take L = List.replicate L a := by
  apply List.ext_getElem
  · simp [word_length]; omega
  · intro k h1 h2
    have hk : k < L := by simpa using h2
    rw [List.getElem_take, List.getElem_drop, List.getElem_replicate]
    have hkn : s + 1 + k < n := by omega
    rw [word_get w (s + 1 + k) hkn]
    exact hother _ (hno (s + 1 + k) (by omega) (by omega) hkn)

-- final position of the f941segment of the m-th b
noncomputable def epos (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (m : ℕ) : ℕ :=
  if m + 1 < cnt n b w n then pos n b w (m + 1) else n

lemma epos_eq (n : ℕ) (hn : 0 < n) (b : Fin 2) (w : Fin n → Fin 2) (hw0 : w ⟨0, hn⟩ = b)
    (m : ℕ) (hm : m < cnt n b w n) : epos n b w m = pos n b w m + 1 + gl n b w m := by
  have hp0 := pos_zero n b w hn hw0
  have hpm := pos_lt n b w m hm
  unfold epos gl
  split_ifs with h
  · have := pos_succ_le n b w m h
    omega
  · omega

lemma epos_le (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2)
    (m : ℕ) : epos n b w m ≤ n := by
  unfold epos
  split_ifs with h
  · exact le_of_lt (pos_lt n b w _ h)
  · exact le_rfl

lemma f941segment (n : ℕ) (hn : 0 < n) (b : Fin 2) (w : Fin n → Fin 2) (hw0 : w ⟨0, hn⟩ = b)
    (a : Fin 2) (hother : ∀ c : Fin 2, c ≠ b → c = a)
    (m : ℕ) (hm : m < cnt n b w n) :
    ((word w).drop (pos n b w m)).take (epos n b w m - pos n b w m) =
      b :: List.replicate (gl n b w m) a := by
  have hpm := pos_lt n b w m hm
  have he := epos_eq n hn b w hw0 m hm
  have hsp := pos_spec n b w m hm
  have hb := hsp.2.2 hpm
  have hlen : epos n b w m - pos n b w m = gl n b w m + 1 := by omega
  rw [hlen]
  obtain ⟨hd, htail⟩ : ((word w).drop (pos n b w m)).head? = some b ∧
      ((word w).drop (pos n b w m)).tail = (word w).drop (pos n b w m + 1) := by
    constructor
    · rw [List.head?_drop, List.getElem?_eq_getElem (by simp [word_length]; omega)]
      congr 1
      rw [word_get w _ (by omega)]
      convert hb using 2
    · rw [List.tail_drop]
  have hcons : (word w).drop (pos n b w m) = b :: (word w).drop (pos n b w m + 1) := by
    have hne : (word w).drop (pos n b w m) ≠ [] := by
      rw [Ne, List.drop_eq_nil_iff]; simp [word_length]; omega
    conv_lhs => rw [← List.cons_head_tail hne]
    rw [htail]
    congr 1
    have := hd
    rw [List.head?_eq_some_head hne] at this
    simpa using this
  rw [hcons, List.take_succ_cons]
  congr 1
  exact seg_replicate n b w a hother (pos n b w m) (gl n b w m) (by
    have := epos_le n b w m; omega)
    (by
  intro t h1 h2 ht hwb
  obtain ⟨m', hm', hpos'⟩ := exists_index n b w t ht hwb
  by_cases hml : m + 1 < cnt n b w n
  · apply no_b_between n b w m t hml (by omega) ?_ ht hwb
    unfold epos at he
    rw [ite_eq_left hml] at he
    unfold gl at h2
    rw [ite_eq_left hml] at h2
    omega
  · have hmm' : m < m' := by
      by_contra hcon
      push Not at hcon
      rcases Nat.eq_or_lt_of_le hcon with heq | hlt2
      · rw [heq] at hpos'; omega
      · have := pos_mono n b w m' m hlt2 hm; omega
    omega)


noncomputable def seg {n : ℕ} (b : Fin 2) (w : Fin n → Fin 2) (m : ℕ) : List (Fin 2) :=
  ((word w).drop (pos n b w m)).take (epos n b w m - pos n b w m)

lemma epos_last (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (m : ℕ) (hm : ¬ m + 1 < cnt n b w n) :
    epos n b w m = n := by
  unfold epos; rw [ite_eq_right hm]

lemma epos_notlast (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (m : ℕ) (hm : m + 1 < cnt n b w n) :
    epos n b w m = pos n b w (m + 1) := by
  unfold epos; rw [ite_eq_left hm]

lemma drop_split (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) (m : ℕ) (hm : m + 1 < cnt n b w n) :
    (word w).drop (pos n b w m) = seg b w m ++ (word w).drop (pos n b w (m + 1)) := by
  unfold seg
  rw [epos_notlast n b w m hm]
  have hle := pos_succ_le n b w m hm
  rw [← List.take_append_drop (pos n b w (m + 1) - pos n b w m) ((word w).drop (pos n b w m))]
  rw [List.drop_drop]
  congr 1
  rw [List.take_append, List.length_take]
  simp only [List.take_take, min_self]
  rw [Nat.min_eq_left (by simp [word_length]; have := pos_lt n b w (m+1) hm; omega)]
  rw [Nat.sub_self, List.take_zero, List.append_nil]
  congr 1
  omega

lemma word_decomp (n : ℕ) (hn : 0 < n) (b : Fin 2) (w : Fin n → Fin 2) (_hw0 : w ⟨0, hn⟩ = b) :
    ∀ m, m < cnt n b w n →
      (word w).drop (pos n b w m) = ((List.range' m (cnt n b w n - m)).map (seg b w)).flatten := by
  intro m hm
  induction h : cnt n b w n - m generalizing m with
  | zero => omega
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, List.flatten_cons]
    by_cases hml : m + 1 < cnt n b w n
    · rw [drop_split n b w m hml]
      congr 1
      exact ih (m + 1) hml (by omega)
    · have hk : k = 0 := by omega
      subst hk
      simp
      unfold seg
      rw [epos_last n b w m hml]
      rw [List.take_of_length_le (by simp [word_length])]

lemma word_eq_flatten (n : ℕ) (hn : 0 < n) (b : Fin 2) (w : Fin n → Fin 2) (hw0 : w ⟨0, hn⟩ = b) :
    word w = ((List.range (cnt n b w n)).map (seg b w)).flatten := by
  have hN : 0 < cnt n b w n := by
    have hc := cnt_succ n b w 0 hn
    rw [ite_eq_left hw0, cnt_zero] at hc
    have := cnt_le_n n b w 1
    simp only [zero_add] at hc
    omega
  have hthis := word_decomp n hn b w hw0 0 hN
  rw [pos_zero n b w hn hw0, List.drop_zero, Nat.sub_zero, ← List.range_eq_range'] at hthis
  exact hthis


lemma mp_flatten {d : ℕ} (A : Fin 2 → Mat d) (L : List (List (Fin 2))) :
    mp A L.flatten = (L.map (mp A)).prod := by
  induction L with
  | nil => simp [mp_nil]
  | cons l L ih => simp [mp_append, ih]

lemma trace_blocks {d : ℕ} (B C : Mat d) (i j : Fin d) (scale : ℂ)
    (hB : ∀ r s, B r s = if r = i ∧ s = j then scale else 0) (x : ℕ → ℂ)
    (hx : ∀ g, x g = scale * ((C ^ g) j i)) (l : List ℕ) (hl : l ≠ []) :
    Matrix.trace ((l.map fun g => B * C ^ g).prod) = (l.map x).prod := by
  induction l with
  | nil => exact absurd rfl hl
  | cons g l ih =>
    cases l with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [trace_B_mul B (C ^ g) i j scale hB, hx]
    | cons g' l' =>
      have ih' := ih (by simp)
      simp only [List.map_cons, List.prod_cons] at ih' ⊢
      have hQ : (B * C ^ g') * (List.map (fun g => B * C ^ g) l').prod =
          B * (C ^ g' * (List.map (fun g => B * C ^ g) l').prod) := by
        rw [mul_assoc]
      rw [hQ, ← mul_assoc, sandwich B _ i j scale hB, Matrix.smul_mul, ← hQ, Matrix.trace_smul,
        ih', ← hx]
      simp [smul_eq_mul]

lemma adv_comp (n : ℕ) (hn : 0 < n) (k t : Fin n) (s : ℕ) :
    adv n hn k (adv n hn t s).val = adv n hn (adv n hn k t.val) s := by
  apply Fin.ext
  simp only [adv_val]
  show (↑k + (↑t + s) % n) % n = ((↑k + ↑t) % n + s) % n
  rw [Nat.add_mod_mod, Nat.mod_add_mod]
  congr 1; omega

lemma adv_roundtrip (n : ℕ) (hn : 0 < n) (k t : Fin n) :
    adv n hn k (adv n hn t (n - k.val)).val = t := by
  apply Fin.ext
  simp only [adv_val]
  rw [Nat.add_mod_mod]
  show (↑k + (↑t + (n - ↑k))) % n = ↑t
  have : ↑k + (↑t + (n - ↑k)) = ↑t + n := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]

lemma gc_rot (n : ℕ) (hn : 0 < n) (b : Fin 2) (w : Fin n → Fin 2) (k : Fin n) (p : Fin n) :
    gc n hn b (fun t => w (adv n hn k t.val)) p = gc n hn b w p := by
  unfold gc
  symm
  apply Finset.card_bij (fun t _ => adv n hn t (n - k.val))
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    obtain ⟨h1, h2, h3⟩ := ht
    have hback : ∀ s, adv n hn k (adv n hn (adv n hn t (n - k.val)) s).val = adv n hn t s := by
      intro s
      rw [adv_comp, adv_roundtrip]
    refine ⟨?_, ?_, ?_⟩
    · show w (adv n hn k _) = b
      have := hback 0
      rw [adv_zero, adv_zero] at this
      rw [this]; exact h1
    · show w (adv n hn k _) = b
      rw [hback]; exact h2
    · intro u hu
      show w (adv n hn k _) ≠ b
      rw [hback]; exact h3 u hu
  · intro t1 _ t2 _ heq
    have h1 := congrArg (fun z => adv n hn z k.val) heq
    have e : ∀ u : Fin n, adv n hn (adv n hn u (n - k.val)) k.val = u := by
      intro u
      apply Fin.ext
      simp only [adv_val]
      rw [Nat.mod_add_mod]
      have : u.val + (n - k.val) + k.val = u.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
    have h2 := congrArg (fun z => adv n hn z k.val) heq
    beta_reduce at h2
    rwa [e, e] at h2
  · intro t ht
    refine ⟨adv n hn k t.val, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      obtain ⟨h1, h2, h3⟩ := ht
      refine ⟨h1, ?_, ?_⟩
      · rw [← adv_comp]; exact h2
      · intro u hu
        rw [← adv_comp]; exact h3 u hu
    · apply Fin.ext
      simp only [adv_val]
      rw [Nat.mod_add_mod]
      have : k.val + t.val + (n - k.val) = t.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]

lemma key_trace {d : ℕ} (n : ℕ) (hn : 0 < n) (A : Fin 2 → Mat d) (b : Fin 2) (i j : Fin d)
    (scale : ℂ) (hB : ∀ r s, A b r s = if r = i ∧ s = j then scale else 0)
    (w : Fin n → Fin 2) (hw : ∃ k, w k = b) :
    Matrix.trace (List.ofFn fun k => A (w k)).prod =
      ∏ p : Fin n, (scale * ((A (1 - b) ^ p.val) j i)) ^ gc n hn b w p := by
  classical
  obtain ⟨k, hk⟩ := hw
  let w' : Fin n → Fin 2 := fun t => w (adv n hn k t.val)
  have hw0 : w' ⟨0, hn⟩ = b := by
    show w (adv n hn k 0) = b
    rw [adv_zero]; exact hk
  have htr : Matrix.trace (List.ofFn fun t => A (w' t)).prod =
      Matrix.trace (List.ofFn fun t => A (w t)).prod := by
    have hrot : (word w).rotate k.val = word w' := word_rotate hn w k
    have h1 : (List.ofFn fun t => A (w' t)) = (List.ofFn fun t => A (w t)).rotate k.val := by
      have := congrArg (List.map A) hrot
      have h3 := congrArg (List.map A) hrot
      simp only [word, List.map_rotate, List.map_ofFn] at h3
      have e1 : (fun t => A (w' t)) = A ∘ w' := rfl
      have e2 : (fun t => A (w t)) = A ∘ w := rfl
      rw [e1, e2]
      exact h3.symm
    have hk : k.val % (List.ofFn fun t => A (w t)).length = k.val := by
      simp [List.length_ofFn, Nat.mod_eq_of_lt k.isLt]
    rw [h1, List.rotate_eq_drop_append_take_mod, hk, List.prod_append, Matrix.trace_mul_comm,
      ← List.prod_append, List.take_append_drop]
  have hgc : ∀ p, gc n hn b w' p = gc n hn b w p := fun p => gc_rot n hn b w k p
  rw [← htr]
  let a := 1 - b
  have hab : a ≠ b := by fin_cases b <;> decide
  have hother := other_letter b a hab
  have hword := word_eq_flatten n hn b w' hw0
  have hprod : (List.ofFn fun t => A (w' t)).prod = mp A (word w') := by
    simp [mp, word, List.map_ofFn, Function.comp_def]
  rw [hprod, hword, mp_flatten]
  have hmap : ((List.range (cnt n b w' n)).map (seg b w')).map (mp A) =
      (List.range (cnt n b w' n)).map (fun m => A b * (A a) ^ gl n b w' m) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro m hm
    rw [List.mem_range] at hm
    simp only [Function.comp_apply]
    unfold seg
    rw [f941segment n hn b w' hw0 a hother m hm]
    simp [mp]
  rw [hmap]
  have hN : 0 < cnt n b w' n := by
    have hc := cnt_succ n b w' 0 hn
    rw [ite_eq_left hw0, cnt_zero] at hc
    have := cnt_le_n n b w' 1
    simp only [zero_add] at hc
    omega
  let x : ℕ → ℂ := fun g => scale * ((A a ^ g) j i)
  have hblk := trace_blocks (A b) (A a) i j scale hB x (fun g => rfl)
    ((List.range (cnt n b w' n)).map (gl n b w')) (by simp; omega)
  rw [List.map_map] at hblk
  simp only [Function.comp_def] at hblk
  rw [hblk]
  have hpg := prod_gc n hn b w' hw0 (fun p => scale * ((A a ^ p.val) j i))
  have hl : (List.map (fun g => scale * (A a ^ g) j i) (List.map (gl n b w') (List.range (cnt n b w' n)))).prod =
      ∏ m ∈ Finset.range (cnt n b w' n), scale * (A a ^ (gl n b w' m % n)) j i := by
    rw [Finset.prod_range, List.map_map, ← List.map_coe_finRange_eq_range, List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro m hm
    have hm' : m.val < cnt n b w' n := m.isLt
    show scale * (A a ^ gl n b w' m.val) j i = scale * (A a ^ (gl n b w' m.val % n)) j i
    rw [Nat.mod_eq_of_lt (gl_lt n hn b w' m.val hm')]
  rw [hl, ← hpg]
  exact Finset.prod_congr rfl fun p _ => by rw [hgc]


lemma gc_zero_pos (n : ℕ) (hn : 0 < n) (b : Fin 2) (w : Fin n → Fin 2) (p : Fin n)
    (h : 0 < gc n hn b w p) : ∃ t, w t = b := by
  unfold gc at h
  rw [Finset.card_pos] at h
  obtain ⟨t, ht⟩ := h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  exact ⟨t, ht.1⟩

lemma gc_le_cnt (n : ℕ) (hn : 0 < n) (b : Fin 2) (w : Fin n → Fin 2) (p : Fin n) :
    gc n hn b w p ≤ cnt n b w n := by
  rw [cnt_full]
  unfold gc
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ht.1

lemma sum_gc (n : ℕ) (hn : 0 < n) (b : Fin 2) (w : Fin n → Fin 2) (hw : ∃ t, w t = b) :
    ∑ p : Fin n, gc n hn b w p = cnt n b w n := by
  classical
  obtain ⟨k, hk⟩ := hw
  let w' : Fin n → Fin 2 := fun t => w (adv n hn k t.val)
  have hw0 : w' ⟨0, hn⟩ = b := by show w (adv n hn k 0) = b; rw [adv_zero]; exact hk
  have hgc : ∀ p, gc n hn b w' p = gc n hn b w p := fun p => gc_rot n hn b w k p
  have hcnt : cnt n b w' n = cnt n b w n := by
    rw [cnt_full, cnt_full]
    symm
    apply Finset.card_bij (fun t _ => adv n hn t (n - k.val))
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      show w (adv n hn k _) = b
      rw [adv_roundtrip]; exact ht
    · intro t1 _ t2 _ heq
      have e : ∀ u : Fin n, adv n hn (adv n hn u (n - k.val)) k.val = u := by
        intro u
        apply Fin.ext
        simp only [adv_val]
        rw [Nat.mod_add_mod]
        have : u.val + (n - k.val) + k.val = u.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
      have h2 := congrArg (fun z => adv n hn z k.val) heq
      beta_reduce at h2
      rwa [e, e] at h2
    · intro t ht
      refine ⟨adv n hn k t.val, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ht
      · apply Fin.ext
        simp only [adv_val]
        rw [Nat.mod_add_mod]
        have : k.val + t.val + (n - k.val) = t.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
  simp_rw [← hgc]
  rw [← hcnt]
  simp_rw [gc_eq_card n hn b w' hw0]
  have hfib := Finset.card_eq_sum_card_fiberwise (s := Finset.range (cnt n b w' n)) (t := Finset.univ)
    (f := fun m => (⟨gl n b w' m % n, Nat.mod_lt _ hn⟩ : Fin n)) (fun m _ => Finset.mem_univ _)
  rw [Finset.card_range] at hfib
  nth_rw 2 [hfib]
  apply Finset.sum_congr rfl
  intro p _
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro m hm
  rw [Finset.mem_range] at hm
  have hmod : gl n b w' m % n = gl n b w' m := Nat.mod_eq_of_lt (gl_lt n hn b w' m hm)
  constructor
  · intro h; apply Fin.ext; show gl n b w' m % n = p.val; rw [hmod]; exact h
  · intro h; have := congrArg Fin.val h; simp only at this; rw [hmod] at this; exact this


lemma one_apply_ne {d : ℕ} (i j : Fin d) (hij : i ≠ j) : (1 : Mat d) j i = 0 := by
  rw [Matrix.one_apply, ite_eq_right (Ne.symm hij)]

-- forward direction
lemma forward (n : ℕ) (hn : 0 < n) (c : (Fin n → Fin 2) → ℂ)
    (d : ℕ) (A : Fin 2 → Mat d) (b : Fin 2) (i j : Fin d) (scale : ℂ)
    (hij : i ≠ j) (_hsc : scale ≠ 0)
    (hB : ∀ r s, A b r s = if r = i ∧ s = j then scale else 0)
    (hc : ∀ w, Matrix.trace (List.ofFn fun k => A (w k)).prod = c w) :
    (∀ w, 0 < gc n hn b w ⟨0, hn⟩ → c w = 0) ∧
    (∀ w, (∃ t, w t = b) → gc n hn b w ⟨0, hn⟩ = 0 → c w = 0 →
      ∃ p, 0 < gc n hn b w p ∧ ¬ ∃ w', (∃ t, w' t = b) ∧ c w' ≠ 0 ∧ 0 < gc n hn b w' p) ∧
    (∀ u v : (Fin n → Fin 2) → ℕ,
      (∀ w, 0 < u w + v w → (∃ t, w t = b) ∧ c w ≠ 0) →
      (∀ p : Fin n, (∑ w, u w * gc n hn b w p) = ∑ w, v w * gc n hn b w p) →
      (∏ w, c w ^ u w) = ∏ w, c w ^ v w) := by
  classical
  let x : Fin n → ℂ := fun p => scale * ((A (1 - b) ^ p.val) j i)
  have hx0 : x ⟨0, hn⟩ = 0 := by
    show scale * ((A (1 - b) ^ (0 : ℕ)) j i) = 0
    rw [pow_zero]
    have h1 : (1 : Mat d) j i = 0 := one_apply_ne i j hij
    show scale * (1 : Mat d) j i = 0
    rw [h1, mul_zero]
  have hkey : ∀ w, (∃ t, w t = b) → c w = ∏ p : Fin n, (x p) ^ gc n hn b w p := by
    intro w hw
    rw [← hc w]
    exact key_trace n hn A b i j scale hB w hw
  refine ⟨?_, ?_, ?_⟩
  · intro w hg
    have hw := gc_zero_pos n hn b w _ hg
    rw [hkey w hw, Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    rw [hx0, zero_pow (by omega)]
  · intro w hw hg0 hcw
    apply Classical.byContradiction
    intro hcon
    push Not at hcon
    -- every p with gc p > 0 occurs in support
    have hall : ∀ p, 0 < gc n hn b w p → x p ≠ 0 := by
      intro p hp
      obtain ⟨w', hw'b, hw'c, hw'g⟩ := hcon p hp
      rw [hkey w' hw'b] at hw'c
      intro hxp
      apply hw'c
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by rw [hxp, zero_pow (by omega)])
    apply (show c w ≠ 0 from ?_) hcw
    rw [hkey w hw]
    apply Finset.prod_ne_zero_iff.mpr
    intro p _
    by_cases hp : gc n hn b w p = 0
    · rw [hp, pow_zero]; exact one_ne_zero
    · exact pow_ne_zero _ (hall p (Nat.pos_of_ne_zero hp))
  · intro u v huv hexp
    -- replace c w by product when used
    have hprod : ∀ u : (Fin n → Fin 2) → ℕ, (∀ w, 0 < u w → (∃ t, w t = b) ∧ c w ≠ 0) →
        ∏ w, c w ^ u w = ∏ p : Fin n, (x p) ^ (∑ w, u w * gc n hn b w p) := by
      intro u hu
      have h1 : ∏ w, c w ^ u w = ∏ w, (∏ p : Fin n, (x p) ^ gc n hn b w p) ^ u w := by
        apply Finset.prod_congr rfl
        intro w _
        by_cases h0 : u w = 0
        · simp [h0]
        · rw [hkey w (hu w (Nat.pos_of_ne_zero h0)).1]
      rw [h1]
      simp_rw [← Finset.prod_pow]
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro p _
      simp_rw [← pow_mul]
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro w _
      ring
    rw [hprod u (fun w h => huv w (by omega)), hprod v (fun w h => huv w (by omega))]
    apply Finset.prod_congr rfl
    intro p _
    rw [hexp p]



abbrev G (n : ℕ) := Fin n → ℤ

lemma cu_root (z : ℂˣ) (m : ℕ) (hm : m ≠ 0) : ∃ r : ℂˣ, r ^ m = z := by
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  let r : ℂ := Complex.exp (Complex.log z / m)
  have hr : r ≠ 0 := Complex.exp_ne_zero _
  refine ⟨Units.mk0 r hr, ?_⟩
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_mk0]
  show r ^ m = z
  rw [← Complex.exp_nat_mul]
  have : (m : ℂ) * (Complex.log z / m) = Complex.log z := by
    field_simp
  rw [this, Complex.exp_log hz]



structure PHom (n : ℕ) where
  K : AddSubgroup (G n)
  f : G n → ℂˣ
  map_add : ∀ a ∈ K, ∀ b ∈ K, f (a + b) = f a * f b
  map_zero : f 0 = 1

lemma PHom.map_neg {n : ℕ} (P : PHom n) (a : G n) (ha : a ∈ P.K) : P.f (-a) = (P.f a)⁻¹ := by
  have h := P.map_add a ha (-a) (P.K.neg_mem ha)
  rw [add_neg_cancel, P.map_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

lemma PHom.map_zsmul {n : ℕ} (P : PHom n) (a : G n) (ha : a ∈ P.K) (k : ℤ) :
    P.f (k • a) = P.f a ^ k := by
  have hnat : ∀ m : ℕ, P.f (m • a) = P.f a ^ m := by
    intro m
    induction m with
    | zero => simp [P.map_zero]
    | succ m ih =>
      rw [succ_nsmul, P.map_add _ (P.K.nsmul_mem ha m) _ ha, ih, pow_succ]
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [natCast_zsmul, hnat, zpow_natCast]
  · rw [neg_zsmul, natCast_zsmul, P.map_neg _ (P.K.nsmul_mem ha m), hnat, zpow_neg, zpow_natCast]

-- one-step extension
lemma extend_step {n : ℕ} (P : PHom n) (e : G n) :
    ∃ Q : PHom n, P.K ≤ Q.K ∧ e ∈ Q.K ∧ ∀ a ∈ P.K, Q.f a = P.f a := by
  classical
  by_cases hex : ∃ m : ℕ, m ≠ 0 ∧ (m : ℤ) • e ∈ P.K
  · -- minimal positive m0
    let m0 := Nat.find hex
    have hm0 : m0 ≠ 0 ∧ (m0 : ℤ) • e ∈ P.K := Nat.find_spec hex
    have hmin : ∀ m : ℕ, m ≠ 0 → (m : ℤ) • e ∈ P.K → m0 ≤ m := fun m h1 h2 => Nat.find_min' hex ⟨h1, h2⟩
    obtain ⟨r, hr⟩ := cu_root (P.f ((m0 : ℤ) • e)) m0 hm0.1
    -- key divisibility
    have hdiv : ∀ k : ℤ, k • e ∈ P.K → (m0 : ℤ) ∣ k := by
      intro k hk
      -- reduce modulo m0
      let q := k / m0
      let rem := k % m0
      have hm0z : (m0 : ℤ) ≠ 0 := by exact_mod_cast hm0.1
      have hkdecomp : k = m0 * q + rem := (Int.mul_ediv_add_emod k m0).symm
      have hrem0 : 0 ≤ rem := Int.emod_nonneg k hm0z
      have hremlt : rem < m0 := Int.emod_lt_of_pos k (by omega)
      have hremK : rem • e ∈ P.K := by
        have : rem • e = k • e - q • ((m0 : ℤ) • e) := by
          rw [hkdecomp, add_smul, mul_smul, smul_comm q (m0 : ℤ) e]
          abel
        rw [this]
        exact P.K.sub_mem hk (P.K.zsmul_mem hm0.2 q)
      by_cases hr0 : rem = 0
      · exact ⟨q, by rw [hkdecomp, hr0, add_zero]⟩
      · exfalso
        have hremnat : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg hrem0
        have hne : rem.toNat ≠ 0 := by omega
        have hmem : (rem.toNat : ℤ) • e ∈ P.K := by rw [hremnat]; exact hremK
        have := hmin rem.toNat hne hmem
        omega
    -- the extended subgroup and value via choice
    let K' : AddSubgroup (G n) :=
      { carrier := {x | ∃ a ∈ P.K, ∃ k : ℤ, x = a + k • e}
        add_mem' := by
          rintro x y ⟨a, ha, k, rfl⟩ ⟨b, hb, l, rfl⟩
          exact ⟨a + b, P.K.add_mem ha hb, k + l, by rw [add_smul]; abel⟩
        zero_mem' := ⟨0, P.K.zero_mem, 0, by simp⟩
        neg_mem' := by
          rintro x ⟨a, ha, k, rfl⟩
          exact ⟨-a, P.K.neg_mem ha, -k, by rw [neg_smul]; abel⟩ }
    have hdec : ∀ x ∈ K', ∃ ak : (G n) × ℤ, ak.1 ∈ P.K ∧ x = ak.1 + ak.2 • e := by
      rintro x ⟨a, ha, k, rfl⟩
      exact ⟨(a, k), ha, rfl⟩
    let ch : G n → (G n) × ℤ := fun x => if h : x ∈ K' then Classical.choose (hdec x h) else (0, 0)
    have hch : ∀ x (h : x ∈ K'), (ch x).1 ∈ P.K ∧ x = (ch x).1 + (ch x).2 • e := by
      intro x h
      simp only [ch, dite_eq_left h]
      exact Classical.choose_spec (hdec x h)
    let fv : G n → ℂˣ := fun x => P.f (ch x).1 * r ^ (ch x).2
    -- well-definedness core
    have hcore : ∀ a ∈ P.K, ∀ a' ∈ P.K, ∀ k k' : ℤ, a + k • e = a' + k' • e →
        P.f a * r ^ k = P.f a' * r ^ k' := by
      intro a ha a' ha' k k' heq
      -- (k - k') • e = a' - a ∈ K
      have hdiff : (k - k') • e ∈ P.K := by
        have : (k - k') • e = a' - a := by
          rw [sub_smul]
          have : a + k • e - k' • e = a' := by rw [heq]; abel
          rw [← this]; abel
        rw [this]
        exact P.K.sub_mem ha' ha
      obtain ⟨q, hq⟩ := hdiv (k - k') hdiff
      -- r ^ (k - k') = P.f ((k-k') • e) = P.f (a' - a)
      have hpow : r ^ (k - k') = P.f ((k - k') • e) := by
        rw [hq, mul_comm, mul_smul, P.map_zsmul _ hm0.2, ← hr, ← zpow_natCast, ← zpow_mul]
        congr 1
        rw [mul_comm]
      have hfa : P.f ((k - k') • e) * P.f a = P.f a' := by
        have hmem : a' - a ∈ P.K := P.K.sub_mem ha' ha
        have : (k - k') • e + a = a' := by
          rw [sub_smul]
          have : a + k • e = a' + k' • e := heq
          calc (k • e - k' • e) + a = (a + k • e) - k' • e := by abel
            _ = (a' + k' • e) - k' • e := by rw [heq]
            _ = a' := by abel
        rw [← P.map_add _ hdiff _ ha, this]
      rw [← hpow] at hfa
      -- r^k = r^(k-k') * r^k'
      have : r ^ k = r ^ (k - k') * r ^ k' := by
        rw [← zpow_add]
        congr 1
        ring
      rw [this, ← hfa]
      simp [mul_comm, mul_assoc]
    refine ⟨⟨K', fv, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro x hx y hy
      have hx' := hch x hx
      have hy' := hch y hy
      have hxy : x + y ∈ K' := K'.add_mem hx hy
      have hxy' := hch (x + y) hxy
      show P.f (ch (x + y)).1 * r ^ (ch (x + y)).2 =
        P.f (ch x).1 * r ^ (ch x).2 * (P.f (ch y).1 * r ^ (ch y).2)
      have := hcore (ch (x + y)).1 hxy'.1 ((ch x).1 + (ch y).1) (P.K.add_mem hx'.1 hy'.1)
        (ch (x + y)).2 ((ch x).2 + (ch y).2) (by
          calc (ch (x + y)).1 + (ch (x + y)).2 • e = x + y := hxy'.2.symm
            _ = ((ch x).1 + (ch x).2 • e) + ((ch y).1 + (ch y).2 • e) := by rw [← hx'.2, ← hy'.2]
            _ = ((ch x).1 + (ch y).1) + ((ch x).2 + (ch y).2) • e := by rw [add_smul]; abel)
      rw [this, P.map_add _ hx'.1 _ hy'.1, zpow_add]
      exact mul_mul_mul_comm _ _ _ _
    · show P.f (ch 0).1 * r ^ (ch 0).2 = 1
      have h0 : (0 : G n) ∈ K' := K'.zero_mem
      have := hcore (ch 0).1 (hch 0 h0).1 0 P.K.zero_mem (ch 0).2 0 (by
        rw [← (hch 0 h0).2]; simp)
      rw [this, P.map_zero]
      simp
    · intro x hx
      exact ⟨x, hx, 0, by simp⟩
    · exact ⟨0, P.K.zero_mem, 1, by simp⟩
    · intro x hx
      have hx' : x ∈ K' := ⟨x, hx, 0, by simp⟩
      show P.f (ch x).1 * r ^ (ch x).2 = P.f x
      have := hcore (ch x).1 (hch x hx').1 x hx (ch x).2 0 (by
        rw [← (hch x hx').2]; simp)
      rw [this]
      simp
  · -- no multiple in K: value ignores the coefficient
    let K' : AddSubgroup (G n) :=
      { carrier := {x | ∃ a ∈ P.K, ∃ k : ℤ, x = a + k • e}
        add_mem' := by
          rintro x y ⟨a, ha, k, rfl⟩ ⟨b, hb, l, rfl⟩
          exact ⟨a + b, P.K.add_mem ha hb, k + l, by rw [add_smul]; abel⟩
        zero_mem' := ⟨0, P.K.zero_mem, 0, by simp⟩
        neg_mem' := by
          rintro x ⟨a, ha, k, rfl⟩
          exact ⟨-a, P.K.neg_mem ha, -k, by rw [neg_smul]; abel⟩ }
    have hdec : ∀ x ∈ K', ∃ ak : (G n) × ℤ, ak.1 ∈ P.K ∧ x = ak.1 + ak.2 • e := by
      rintro x ⟨a, ha, k, rfl⟩
      exact ⟨(a, k), ha, rfl⟩
    let ch : G n → (G n) × ℤ := fun x => if h : x ∈ K' then Classical.choose (hdec x h) else (0, 0)
    have hch : ∀ x (h : x ∈ K'), (ch x).1 ∈ P.K ∧ x = (ch x).1 + (ch x).2 • e := by
      intro x h
      simp only [ch, dite_eq_left h]
      exact Classical.choose_spec (hdec x h)
    let fv : G n → ℂˣ := fun x => P.f (ch x).1
    have huniq : ∀ a ∈ P.K, ∀ a' ∈ P.K, ∀ k k' : ℤ, a + k • e = a' + k' • e → a = a' := by
      intro a ha a' ha' k k' heq
      have hdiff : (k - k') • e ∈ P.K := by
        have : (k - k') • e = a' - a := by
          rw [sub_smul]
          have : a + k • e - k' • e = a' := by rw [heq]; abel
          rw [← this]; abel
        rw [this]
        exact P.K.sub_mem ha' ha
      have hkk : k = k' := by
        by_contra hne
        apply hex
        have hpos : (k - k').natAbs ≠ 0 := by
          rw [Int.natAbs_ne_zero]; omega
        refine ⟨(k - k').natAbs, hpos, ?_⟩
        rcases Int.natAbs_eq (k - k') with h | h
        · rw [← h]; exact hdiff
        · have : ((k - k').natAbs : ℤ) • e = -((k - k') • e) := by
            have hneg : ((k - k').natAbs : ℤ) = -(k - k') := by omega
            rw [hneg, neg_smul]
          rw [this]
          exact P.K.neg_mem hdiff
      have : a + k • e = a' + k • e := by rw [heq, hkk]
      exact add_right_cancel this
    have hcore : ∀ a ∈ P.K, ∀ a' ∈ P.K, ∀ k k' : ℤ, a + k • e = a' + k' • e → P.f a = P.f a' := by
      intro a ha a' ha' k k' heq
      rw [huniq a ha a' ha' k k' heq]
    refine ⟨⟨K', fv, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro x hx y hy
      have hx' := hch x hx
      have hy' := hch y hy
      have hxy' := hch (x + y) (K'.add_mem hx hy)
      show P.f (ch (x + y)).1 = P.f (ch x).1 * P.f (ch y).1
      rw [← P.map_add _ hx'.1 _ hy'.1]
      exact hcore _ hxy'.1 _ (P.K.add_mem hx'.1 hy'.1) _ _ (by
        calc (ch (x + y)).1 + (ch (x + y)).2 • e = x + y := hxy'.2.symm
            _ = ((ch x).1 + (ch x).2 • e) + ((ch y).1 + (ch y).2 • e) := by rw [← hx'.2, ← hy'.2]
            _ = ((ch x).1 + (ch y).1) + ((ch x).2 + (ch y).2) • e := by rw [add_smul]; abel)
    · have h0 : (0 : G n) ∈ K' := K'.zero_mem
      show P.f (ch 0).1 = 1
      rw [hcore _ (hch 0 h0).1 0 P.K.zero_mem (ch 0).2 0 (by rw [← (hch 0 h0).2]; simp), P.map_zero]
    · intro x hx
      exact ⟨x, hx, 0, by simp⟩
    · exact ⟨0, P.K.zero_mem, 1, by simp⟩
    · intro x hx
      have hx' : x ∈ K' := ⟨x, hx, 0, by simp⟩
      show P.f (ch x).1 = P.f x
      exact hcore _ (hch x hx').1 x hx (ch x).2 0 (by rw [← (hch x hx').2]; simp)


lemma extend_list {n : ℕ} (l : List (G n)) (P : PHom n) :
    ∃ Q : PHom n, P.K ≤ Q.K ∧ (∀ e ∈ l, e ∈ Q.K) ∧ ∀ a ∈ P.K, Q.f a = P.f a := by
  induction l generalizing P with
  | nil => exact ⟨P, le_rfl, by simp, fun a _ => rfl⟩
  | cons e l ih =>
    obtain ⟨P1, h1, he, hf1⟩ := extend_step P e
    obtain ⟨Q, h2, hl, hf2⟩ := ih P1
    refine ⟨Q, h1.trans h2, ?_, ?_⟩
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | hmem
      · exact h2 he
      · exact hl e' hmem
    · intro a ha
      rw [hf2 a (h1 ha), hf1 a ha]

lemma extend_all {n : ℕ} (P : PHom n) :
    ∃ φ : G n → ℂˣ, (∀ a b, φ (a + b) = φ a * φ b) ∧ ∀ a ∈ P.K, φ a = P.f a := by
  obtain ⟨Q, hle, hall, hf⟩ := extend_list (List.ofFn fun i : Fin n => (Pi.single i 1 : G n)) P
  have htop : ∀ x : G n, x ∈ Q.K := by
    intro x
    have hx : x = ∑ i : Fin n, x i • (Pi.single i 1 : G n) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    apply Q.K.sum_mem
    intro i _
    apply Q.K.zsmul_mem
    exact hall _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact ⟨Q.f, fun a b => Q.map_add a (htop a) b (htop b), fun a ha => hf a ha⟩


-- splitting integer coefficient functions into positive and negative parts
def f941posPart {ι : Type} (u : ι → ℤ) : ι → ℕ := fun i => (u i).toNat
def f941negPart {ι : Type} (u : ι → ℤ) : ι → ℕ := fun i => (-u i).toNat

lemma pos_neg_split {ι : Type} (u : ι → ℤ) (i : ι) : (f941posPart u i : ℤ) - (f941negPart u i : ℤ) = u i := by
  unfold f941posPart f941negPart
  omega

lemma combo_split {n : ℕ} {ι : Type} [Fintype ι] (g : ι → G n) (u : ι → ℤ) :
    ∑ i, u i • g i = (∑ i, (f941posPart u i : ℤ) • g i) - ∑ i, (f941negPart u i : ℤ) • g i := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_smul, pos_neg_split]


lemma prod_pow_units (n : ℕ) (c : (Fin n → Fin 2) → ℂ)
    (u : (Fin n → Fin 2) → ℕ) (hu : ∀ w, 0 < u w → c w ≠ 0) :
    ∏ w, c w ^ u w ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro w _
  by_cases h : u w = 0
  · rw [h, pow_zero]; exact one_ne_zero
  · exact pow_ne_zero _ (hu w (Nat.pos_of_ne_zero h))

lemma backward_x (n : ℕ) (hn : 0 < n) (c : (Fin n → Fin 2) → ℂ) (b : Fin 2)
    (hc1 : ∀ w, 0 < gc n hn b w ⟨0, hn⟩ → c w = 0)
    (hc2 : ∀ w, (∃ t, w t = b) → gc n hn b w ⟨0, hn⟩ = 0 → c w = 0 →
      ∃ p, 0 < gc n hn b w p ∧ ¬ ∃ w', (∃ t, w' t = b) ∧ c w' ≠ 0 ∧ 0 < gc n hn b w' p)
    (hc3 : ∀ u v : (Fin n → Fin 2) → ℕ,
      (∀ w, 0 < u w + v w → (∃ t, w t = b) ∧ c w ≠ 0) →
      (∀ p : Fin n, (∑ w, u w * gc n hn b w p) = ∑ w, v w * gc n hn b w p) →
      (∏ w, c w ^ u w) = ∏ w, c w ^ v w) :
    ∃ x : Fin n → ℂ, x ⟨0, hn⟩ = 0 ∧
      (∀ p, x p ≠ 0 ↔ ∃ w', (∃ t, w' t = b) ∧ c w' ≠ 0 ∧ 0 < gc n hn b w' p) ∧
      (∀ w, (∃ t, w t = b) → c w = ∏ p : Fin n, (x p) ^ gc n hn b w p) := by
  classical
  let Good : (Fin n → Fin 2) → Prop := fun w => (∃ t, w t = b) ∧ c w ≠ 0
  let g : (Fin n → Fin 2) → G n := fun w p => if Good w then (gc n hn b w p : ℤ) else 0
  let H : AddSubgroup (G n) := AddSubgroup.closure (Set.range g)
  -- combination
  let combo : ((Fin n → Fin 2) → ℤ) → G n := fun u => ∑ w, u w • g w
  have hcombo_mem : ∀ u, combo u ∈ H := by
    intro u
    apply H.sum_mem
    intro w _
    apply H.zsmul_mem
    exact AddSubgroup.subset_closure ⟨w, rfl⟩
  have hcombo_surj : ∀ h ∈ H, ∃ u, combo u = h := by
    intro h hh
    let S : AddSubgroup (G n) :=
      { carrier := {x | ∃ u, combo u = x}
        add_mem' := by
          rintro x y ⟨u, rfl⟩ ⟨v, rfl⟩
          refine ⟨u + v, ?_⟩
          show ∑ w, (u + v) w • g w = _
          simp only [combo, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        zero_mem' := ⟨0, by simp [combo]⟩
        neg_mem' := by
          rintro x ⟨u, rfl⟩
          refine ⟨-u, ?_⟩
          show ∑ w, (-u) w • g w = -∑ w, u w • g w
          simp [neg_smul] }
    have hHS : H ≤ S := by
      apply (AddSubgroup.closure_le S).mpr
      rintro x ⟨w, rfl⟩
      refine ⟨Pi.single w 1, ?_⟩
      show ∑ w', (Pi.single w 1 : (Fin n → Fin 2) → ℤ) w' • g w' = g w
      rw [Finset.sum_eq_single w]
      · simp
      · intro w' _ hne
        simp [hne]
      · simp
    exact hHS hh
  -- value of a coefficient function
  let pr : ((Fin n → Fin 2) → ℕ) → ℂ := fun u => ∏ w, c w ^ u w
  let val : ((Fin n → Fin 2) → ℤ) → ℂ := fun u => pr (f941posPart u) / pr (f941negPart u)
  have hsupp : ∀ u : (Fin n → Fin 2) → ℕ, (∀ w, 0 < u w → Good w) → pr u ≠ 0 := by
    intro u hu
    exact prod_pow_units n c u (fun w h => (hu w h).2)
  -- combo coordinate formula
  have hcoord : ∀ u p, combo u p = ∑ w, u w * g w p := by
    intro u p
    simp [combo, Finset.sum_apply]
  -- the key invariance
  have hinv : ∀ u v, (∀ w, ¬ Good w → u w = 0) → (∀ w, ¬ Good w → v w = 0) →
      combo u = combo v → val u = val v := by
    intro u v hu hv huv
    have hco : ∀ p, (∑ w, ((f941posPart u w + f941negPart v w : ℕ) : ℤ) * (gc n hn b w p : ℤ)) =
        ∑ w, ((f941posPart v w + f941negPart u w : ℕ) : ℤ) * (gc n hn b w p : ℤ) := by
      intro p
      have h1 := congrFun huv p
      rw [hcoord, hcoord] at h1
      have hsplit : ∀ (t : (Fin n → Fin 2) → ℤ) w, t w * g w p =
          ((f941posPart t w : ℕ) : ℤ) * g w p - ((f941negPart t w : ℕ) : ℤ) * g w p := by
        intro t w
        rw [← sub_mul, pos_neg_split]
      simp_rw [hsplit] at h1
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h1
      have hg : ∀ w, g w p = if Good w then (gc n hn b w p : ℤ) else 0 := fun w => rfl
      -- move terms
      have key : ∑ w, ((f941posPart u w : ℕ) : ℤ) * g w p + ∑ w, ((f941negPart v w : ℕ) : ℤ) * g w p =
          ∑ w, ((f941posPart v w : ℕ) : ℤ) * g w p + ∑ w, ((f941negPart u w : ℕ) : ℤ) * g w p := by
        linarith
      simp_rw [← Finset.sum_add_distrib] at key
      -- since coefficients vanish off Good, both sides agree with g version
      have hzero : ∀ (t : (Fin n → Fin 2) → ℤ), (∀ w, ¬ Good w → t w = 0) → ∀ w, ¬ Good w →
          f941posPart t w = 0 ∧ f941negPart t w = 0 := by
        intro t ht w hng
        have := ht w hng
        unfold f941posPart f941negPart
        omega
      have L1 : ∑ w, ((f941posPart u w + f941negPart v w : ℕ) : ℤ) * (gc n hn b w p : ℤ) =
          ∑ w, (((f941posPart u w : ℕ) : ℤ) * g w p + ((f941negPart v w : ℕ) : ℤ) * g w p) := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : Good w
        · simp [g, hw]; ring
        · have h1 := hzero u hu w hw
          have h2 := hzero v hv w hw
          simp [g, hw, h1.1, h2.2]
      have L2 : ∑ w, ((f941posPart v w + f941negPart u w : ℕ) : ℤ) * (gc n hn b w p : ℤ) =
          ∑ w, (((f941posPart v w : ℕ) : ℤ) * g w p + ((f941negPart u w : ℕ) : ℤ) * g w p) := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : Good w
        · simp [g, hw]; ring
        · have h1 := hzero v hv w hw
          have h2 := hzero u hu w hw
          simp [g, hw, h1.1, h2.2]
      rw [L1, L2, key]
    have hnat : ∀ p, (∑ w, (f941posPart u w + f941negPart v w) * gc n hn b w p) =
        ∑ w, (f941posPart v w + f941negPart u w) * gc n hn b w p := by
      intro p
      have := hco p
      exact_mod_cast this
    have hcond : (∏ w, c w ^ (f941posPart u w + f941negPart v w)) = ∏ w, c w ^ (f941posPart v w + f941negPart u w) := by
      apply hc3
      · intro w hw
        have hzero : ∀ (t : (Fin n → Fin 2) → ℤ), (∀ w, ¬ Good w → t w = 0) → ¬ Good w →
            f941posPart t w = 0 ∧ f941negPart t w = 0 := by
          intro t ht hng
          have := ht w hng
          unfold f941posPart f941negPart
          omega
        by_contra hng
        have h1 := hzero u hu hng
        have h2 := hzero v hv hng
        omega
      · exact hnat
    -- translate to val
    have hpu : pr (f941posPart u) * pr (f941negPart v) = pr (f941posPart v) * pr (f941negPart u) := by
      unfold pr
      simp_rw [← Finset.prod_mul_distrib, ← pow_add]
      exact hcond
    have hnu : pr (f941negPart u) ≠ 0 := hsupp _ (by
      intro w hw
      by_contra hng
      have := hu w hng
      unfold f941negPart at hw
      omega)
    have hnv : pr (f941negPart v) ≠ 0 := hsupp _ (by
      intro w hw
      by_contra hng
      have := hv w hng
      unfold f941negPart at hw
      omega)
    show pr (f941posPart u) / pr (f941negPart u) = pr (f941posPart v) / pr (f941negPart v)
    rw [div_eq_div_iff hnu hnv]
    exact hpu
  -- normalise coefficients to vanish off Good
  let nrm : ((Fin n → Fin 2) → ℤ) → ((Fin n → Fin 2) → ℤ) := fun u w => if Good w then u w else 0
  have hnrm : ∀ u, combo (nrm u) = combo u := by
    intro u
    show ∑ w, nrm u w • g w = ∑ w, u w • g w
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : Good w
    · simp [nrm, hw]
    · have : g w = 0 := by funext p; simp [g, hw]
      simp [nrm, hw, this]
  have hnrm_supp : ∀ u w, ¬ Good w → nrm u w = 0 := by
    intro u w hw; simp [nrm, hw]
  -- choose coefficients for each element of H
  let coef : G n → ((Fin n → Fin 2) → ℤ) := fun h =>
    if hh : h ∈ H then nrm (Classical.choose (hcombo_surj h hh)) else 0
  have hcoef : ∀ h (hh : h ∈ H), combo (coef h) = h := by
    intro h hh
    simp only [coef, dite_eq_left hh]
    rw [hnrm]
    exact Classical.choose_spec (hcombo_surj h hh)
  have hcoef_supp : ∀ h w, ¬ Good w → coef h w = 0 := by
    intro h w hw
    simp only [coef]
    split_ifs
    · exact hnrm_supp _ _ hw
    · rfl
  let fH : G n → ℂˣ := fun h =>
    if hv : val (coef h) ≠ 0 then Units.mk0 (val (coef h)) hv else 1
  have hval_ne : ∀ u, (∀ w, ¬ Good w → u w = 0) → val u ≠ 0 := by
    intro u hu
    apply div_ne_zero
    · apply hsupp
      intro w hw
      by_contra hng
      have := hu w hng
      unfold f941posPart at hw
      omega
    · apply hsupp
      intro w hw
      by_contra hng
      have := hu w hng
      unfold f941negPart at hw
      omega
  have hfH_val : ∀ h, fH h = Units.mk0 (val (coef h)) (hval_ne _ (hcoef_supp h)) ∨
      (val (coef h) = 0) := by
    intro h
    left
    simp only [fH]
    rw [dite_eq_left (hval_ne _ (hcoef_supp h))]
  -- multiplicativity on H
  have hval_add : ∀ u v, (∀ w, ¬ Good w → u w = 0) → (∀ w, ¬ Good w → v w = 0) →
      val (u + v) = val u * val v := by
    intro u v hu hv
    have hsuppZ : ∀ (t : (Fin n → Fin 2) → ℤ), (∀ w, ¬ Good w → t w = 0) →
        (∀ w, 0 < f941posPart t w → Good w) ∧ (∀ w, 0 < f941negPart t w → Good w) := by
      intro t ht
      constructor <;> intro w hw <;> by_contra hng <;>
        (have := ht w hng; simp only [f941posPart, f941negPart] at hw; omega)
    have huv : ∀ w, ¬ Good w → (u + v) w = 0 := fun w hw => by simp [hu w hw, hv w hw]
    have hpt : ∀ w, f941posPart (u + v) w + f941negPart u w + f941negPart v w =
        f941posPart u w + f941posPart v w + f941negPart (u + v) w := by
      intro w
      have e1 := pos_neg_split (u + v) w
      have e2 := pos_neg_split u w
      have e3 := pos_neg_split v w
      simp only [Pi.add_apply] at e1
      omega
    have hpu : pr (f941posPart (u + v)) * pr (f941negPart u) * pr (f941negPart v) =
        pr (f941posPart u) * pr (f941posPart v) * pr (f941negPart (u + v)) := by
      unfold pr
      simp_rw [← Finset.prod_mul_distrib, ← pow_add]
      apply Finset.prod_congr rfl
      intro w _
      congr 1
      have := hpt w
      omega
    have d1 : pr (f941negPart (u + v)) ≠ 0 := hsupp _ (hsuppZ _ huv).2
    have d2 : pr (f941negPart u) ≠ 0 := hsupp _ (hsuppZ _ hu).2
    have d3 : pr (f941negPart v) ≠ 0 := hsupp _ (hsuppZ _ hv).2
    show pr (f941posPart (u + v)) / pr (f941negPart (u + v)) =
      pr (f941posPart u) / pr (f941negPart u) * (pr (f941posPart v) / pr (f941negPart v))
    rw [div_mul_div_comm, div_eq_div_iff d1 (mul_ne_zero d2 d3)]
    linear_combination hpu
  -- combo additive
  have hcombo_add : ∀ u v, combo (u + v) = combo u + combo v := by
    intro u v
    show ∑ w, (u + v) w • g w = _
    simp only [combo, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hcombo_zero : combo 0 = 0 := by simp [combo]
  -- PHom on H
  let P0 : PHom n :=
    { K := H
      f := fH
      map_add := by
        intro x hx y hy
        have hxy : x + y ∈ H := H.add_mem hx hy
        have hval : val (coef (x + y)) = val (coef x + coef y) := by
          apply hinv
          · exact hcoef_supp _
          · intro w hw; simp [hcoef_supp x w hw, hcoef_supp y w hw]
          · rw [hcoef _ hxy, hcombo_add, hcoef _ hx, hcoef _ hy]
        have e1 := hval_ne (coef (x + y)) (hcoef_supp _)
        have e2 := hval_ne (coef x) (hcoef_supp _)
        have e3 := hval_ne (coef y) (hcoef_supp _)
        simp only [fH, dite_eq_left e1, dite_eq_left e2, dite_eq_left e3]
        apply Units.ext
        simp only [Units.val_mul, Units.val_mk0]
        rw [hval, hval_add _ _ (hcoef_supp x) (hcoef_supp y)]
      map_zero := by
        have h0 : (0 : G n) ∈ H := H.zero_mem
        have hval : val (coef 0) = 1 := by
          have := hval_add (coef 0) (coef 0) (hcoef_supp _) (hcoef_supp _)
          -- val = val * val and val ≠ 0
          have hadd : coef 0 + coef 0 = coef 0 + coef 0 := rfl
          have hv : val (coef 0 + coef 0) = val (coef 0) := by
            apply hinv
            · intro w hw; simp [hcoef_supp 0 w hw]
            · exact hcoef_supp _
            · rw [hcombo_add, hcoef _ h0]
              simp
          rw [hv] at this
          have hne := hval_ne (coef 0) (hcoef_supp _)
          have : val (coef 0) * (val (coef 0) - 1) = 0 := by linear_combination -this
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h hne
          · linear_combination h
        have e1 := hval_ne (coef 0) (hcoef_supp _)
        simp only [fH, dite_eq_left e1]
        apply Units.ext
        simp [hval] }
  obtain ⟨φ, hφadd, hφext⟩ := extend_all P0
  -- x values
  let xu : Fin n → ℂˣ := fun p => φ (Pi.single p 1)
  let x : Fin n → ℂ := fun p =>
    if ∃ w', (∃ t, w' t = b) ∧ c w' ≠ 0 ∧ 0 < gc n hn b w' p then (xu p : ℂ) else 0
  -- φ on generator
  have hgen : ∀ w, Good w → g w ∈ H := fun w hw => AddSubgroup.subset_closure ⟨w, rfl⟩
  have hφg : ∀ w, Good w → φ (g w) = fH (g w) := fun w hw => hφext _ (hgen w hw)
  have hfHg : ∀ w, Good w → (fH (g w) : ℂ) = c w := by
    intro w hw
    -- coef of g w can be taken as Pi.single w 1
    let sw : (Fin n → Fin 2) → ℤ := fun w' => if w' = w then 1 else 0
    have hsw : combo (nrm sw) = g w := by
      rw [hnrm]
      show ∑ w', sw w' • g w' = g w
      rw [Finset.sum_eq_single w]
      · simp [sw]
      · intro w' _ hne
        simp [sw, hne]
      · simp
    have hval : val (coef (g w)) = val (nrm sw) := by
      refine hinv _ _ (hcoef_supp _) (hnrm_supp _) ?_
      rw [hcoef _ (hgen w hw), hsw]
    have hns : nrm sw = sw := by
      funext w'
      by_cases h : w' = w
      · subst h; simp [nrm, sw, hw]
      · simp [nrm, sw, h]
    have hpos : f941posPart sw = fun w' => if w' = w then 1 else 0 := by
      funext w'; by_cases h : w' = w <;> simp [f941posPart, sw, h]
    have hneg : f941negPart sw = fun _ => 0 := by
      funext w'; by_cases h : w' = w <;> simp [f941negPart, sw, h]
    have hvalsw : val sw = c w := by
      show pr (f941posPart sw) / pr (f941negPart sw) = c w
      rw [hpos, hneg]
      unfold pr
      rw [Finset.prod_eq_single w]
      · simp
      · intro w' _ hne; simp [hne]
      · simp

    have e1 := hval_ne (coef (g w)) (hcoef_supp _)
    simp only [fH, dite_eq_left e1, Units.val_mk0]
    rw [hval, hns, hvalsw]
  -- φ (g w) as product of xu
  have hgsum : ∀ w, Good w → g w = ∑ p : Fin n, (gc n hn b w p : ℤ) • (Pi.single p 1 : G n) := by
    intro w hw
    ext q
    simp [g, hw, Finset.sum_apply, Pi.single_apply]
  have hφpow : ∀ (z : G n) (k : ℤ), φ (k • z) = φ z ^ k := by
    intro z k
    have hnat : ∀ m : ℕ, φ (m • z) = φ z ^ m := by
      intro m
      induction m with
      | zero =>
        simp
        have := hφadd 0 0
        simp at this
        exact this
      | succ m ih => rw [succ_nsmul, hφadd, ih, pow_succ]
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · rw [natCast_zsmul, hnat, zpow_natCast]
    · rw [neg_zsmul, natCast_zsmul]
      have := hφadd (m • z) (-(m • z))
      rw [add_neg_cancel] at this
      have h0 : φ 0 = 1 := by
        have := hφadd 0 0; simp at this; exact this
      rw [h0] at this
      rw [zpow_neg, zpow_natCast, ← hnat]
      exact eq_inv_of_mul_eq_one_right this.symm
  have hφprod : ∀ w, Good w → (φ (g w) : ℂ) = ∏ p : Fin n, ((xu p : ℂ)) ^ gc n hn b w p := by
    intro w hw
    rw [hgsum w hw]
    have : ∀ s : Finset (Fin n), φ (∑ p ∈ s, (gc n hn b w p : ℤ) • (Pi.single p 1 : G n)) =
        ∏ p ∈ s, φ (Pi.single p 1) ^ (gc n hn b w p : ℤ) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp
        have := hφadd 0 0; simp at this; exact this
      | insert p s hp ih =>
        rw [Finset.sum_insert hp, Finset.prod_insert hp, hφadd, ih, hφpow]
    rw [this]
    simp [xu, Units.coe_prod]
  refine ⟨x, ?_, ?_, ?_⟩
  · -- x 0 = 0 because 0 not in support
    show (if ∃ w', (∃ t, w' t = b) ∧ c w' ≠ 0 ∧ 0 < gc n hn b w' ⟨0, hn⟩ then _ else 0) = 0
    rw [ite_eq_right]
    rintro ⟨w', _, hw'c, hw'g⟩
    exact hw'c (hc1 w' hw'g)
  · intro p
    by_cases hs : ∃ w', (∃ t, w' t = b) ∧ c w' ≠ 0 ∧ 0 < gc n hn b w' p
    · simp only [x, ite_eq_left hs]
      exact ⟨fun _ => hs, fun _ => (xu p).ne_zero⟩
    · simp only [x, ite_eq_right hs]
      exact ⟨fun h => absurd rfl h, fun h => absurd h hs⟩
  · intro w hw
    by_cases hcw : c w = 0
    · rw [hcw]
      by_cases hg0 : gc n hn b w ⟨0, hn⟩ = 0
      · obtain ⟨p, hp, hns⟩ := hc2 w hw hg0 hcw
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ p)
        have : x p = 0 := by simp only [x]; rw [ite_eq_right hns]
        rw [this, zero_pow (by omega)]
      · symm
        apply Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n))
        have hns : ¬ ∃ w', (∃ t, w' t = b) ∧ c w' ≠ 0 ∧ 0 < gc n hn b w' ⟨0, hn⟩ := by
          rintro ⟨w', _, hw'c, hw'g⟩
          exact hw'c (hc1 w' hw'g)
        have : x ⟨0, hn⟩ = 0 := by simp only [x]; rw [ite_eq_right hns]
        rw [this, zero_pow hg0]
    · have hgood : Good w := ⟨hw, hcw⟩
      rw [← hfHg w hgood, ← hφg w hgood, hφprod w hgood]
      apply Finset.prod_congr rfl
      intro p _
      by_cases hp : gc n hn b w p = 0
      · simp [hp]
      · have hs : ∃ w', (∃ t, w' t = b) ∧ c w' ≠ 0 ∧ 0 < gc n hn b w' p :=
          ⟨w, hw, hcw, Nat.pos_of_ne_zero hp⟩
        simp only [x, ite_eq_left hs]


noncomputable def croot (z : ℂ) (n : ℕ) : ℂ := if z = 0 then 0 else Complex.exp (Complex.log z / n)

lemma croot_pow (z : ℂ) (n : ℕ) (hn : n ≠ 0) : croot z n ^ n = z := by
  unfold croot
  split_ifs with h
  · rw [h, zero_pow hn]
  · rw [← Complex.exp_nat_mul]
    have : (n : ℂ) * (Complex.log z / n) = Complex.log z := by
      field_simp
    rw [this, Complex.exp_log h]

abbrev I0 (n : ℕ) : Fin (n + 2) := ⟨0, by omega⟩
abbrev In (n : ℕ) : Fin (n + 2) := ⟨n, by omega⟩
abbrev IL (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩

noncomputable def SM (n : ℕ) (x : Fin n → ℂ) (α : ℂ) : Mat (n + 2) :=
  Matrix.of fun r c =>
    if r.val = n + 1 ∧ c.val = n + 1 then α
    else if h : r.val = n ∧ c.val + 1 < n then x ⟨c.val + 1, h.2⟩
    else if r.val < n ∧ c.val + 1 = r.val then 1
    else 0

lemma SM_apply (n : ℕ) (x : Fin n → ℂ) (α : ℂ) (r c : Fin (n + 2)) :
    SM n x α r c =
      if r.val = n + 1 ∧ c.val = n + 1 then α
      else if h : r.val = n ∧ c.val + 1 < n then x ⟨c.val + 1, h.2⟩
      else if r.val < n ∧ c.val + 1 = r.val then 1
      else 0 := rfl

lemma val_lt (n : ℕ) (r : Fin (n + 2)) : r.val < n + 2 := r.isLt

lemma SM_col_top (n : ℕ) (x : Fin n → ℂ) (α : ℂ) (r : Fin (n + 2)) :
    SM n x α r (In n) = 0 := by
  have hr := val_lt n r
  have e : (In n).val = n := rfl
  rw [SM_apply]
  rw [e]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma SM_row_top (n : ℕ) (x : Fin n → ℂ) (α : ℂ) (c : Fin (n + 2)) (hc : c.val ≤ n) :
    SM n x α (IL n) c = 0 := by
  have hc' := val_lt n c
  have e : (IL n).val = n + 1 := rfl
  rw [SM_apply]
  rw [e]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma SM_col_last (n : ℕ) (x : Fin n → ℂ) (α : ℂ) (r : Fin (n + 2)) (hr : r.val ≤ n) :
    SM n x α r (IL n) = 0 := by
  have hr' := val_lt n r
  have e : (IL n).val = n + 1 := rfl
  rw [SM_apply]
  rw [e]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma SM_last_last (n : ℕ) (x : Fin n → ℂ) (α : ℂ) :
    SM n x α (IL n) (IL n) = α := by
  have e : (IL n).val = n + 1 := rfl
  rw [SM_apply]
  rw [e]
  exact ite_eq_left ⟨rfl, rfl⟩

lemma SM_upper (n : ℕ) (x : Fin n → ℂ) (α : ℂ) (r c : Fin (n + 2))
    (hr : r.val ≤ n) (hc : c.val ≤ n) (h : r.val ≤ c.val) : SM n x α r c = 0 := by
  have hr' := val_lt n r
  have hc' := val_lt n c
  rw [SM_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma SM_pow_block (n : ℕ) (x : Fin n → ℂ) (α : ℂ) (m : ℕ) :
    ∀ r c : Fin (n + 2),
      (r.val ≤ n ∧ c.val = n + 1) ∨ (r.val = n + 1 ∧ c.val ≤ n) →
      (SM n x α ^ m) r c = 0 := by
  induction m with
  | zero =>
    intro r c h
    have hr' := val_lt n r
    have hc' := val_lt n c
    rw [pow_zero, Matrix.one_apply]
    apply ite_eq_right
    rintro rfl
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  | succ m ih =>
    intro r c h
    have hr' := val_lt n r
    have hc' := val_lt n c
    rcases h with ⟨hr, hc⟩ | ⟨hr, hc⟩
    · rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      have hk' := val_lt n k
      by_cases hk : k.val = n + 1
      · rw [ih r k (Or.inl ⟨hr, hk⟩), zero_mul]
      · have hcc : c = IL n := Fin.ext hc
        rw [hcc, SM_col_last n x α k (by omega), mul_zero]
    · rw [pow_succ', Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      have hk' := val_lt n k
      by_cases hk : k.val = n + 1
      · rw [ih k c (Or.inr ⟨hk, hc⟩), mul_zero]
      · have hrr : r = IL n := Fin.ext hr
        rw [hrr, SM_row_top n x α k (by omega), zero_mul]

lemma SM_pow_last (n : ℕ) (x : Fin n → ℂ) (α : ℂ) (m : ℕ) :
    (SM n x α ^ m) (IL n) (IL n) = α ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, Matrix.one_apply_eq]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_eq_single (IL n)]
    · rw [ih, SM_last_last, pow_succ]
    · intro k _ hk
      have hk' := val_lt n k
      have hne : k.val ≠ n + 1 := fun h => hk (Fin.ext h)
      rw [SM_col_last n x α k (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma SM_pow_upper_zero (n : ℕ) (x : Fin n → ℂ) (α : ℂ) (m : ℕ) (hm : 1 ≤ m) :
    ∀ r c : Fin (n + 2), r.val ≤ n → c.val ≤ n → r.val ≤ c.val →
      (SM n x α ^ m) r c = 0 := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro r c hr hc h
    rw [pow_one]
    exact SM_upper n x α r c hr hc h
  | succ m hm ih =>
    intro r c hr hc h
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    have hk' := val_lt n k
    by_cases hk : k.val = n + 1
    · rw [SM_pow_block n x α m r k (Or.inl ⟨hr, hk⟩), zero_mul]
    · by_cases hkc : k.val ≤ c.val
      · rw [SM_upper n x α k c (by omega) hc hkc, mul_zero]
      · rw [ih r k hr (by omega) (by omega), zero_mul]

lemma SM_col_eval (n : ℕ) (x : Fin n → ℂ) (α : ℂ) (q : ℕ) (hq : q + 1 < n)
    (r : Fin (n + 2)) :
    SM n x α r ⟨q, by omega⟩ =
      if r.val = q + 1 then 1 else if r.val = n then x ⟨q + 1, hq⟩ else 0 := by
  have hr := val_lt n r
  have e : (⟨q, by omega⟩ : Fin (n + 2)).val = q := rfl
  rw [SM_apply]
  rw [e]
  by_cases h1 : r.val = n + 1
  · have c1 : ¬ (r.val = n + 1 ∧ q = n + 1) := by omega
    have c2 : ¬ (r.val = n ∧ q + 1 < n) := by omega
    have c3 : ¬ (r.val < n ∧ q + 1 = r.val) := by omega
    have c4 : ¬ (r.val = q + 1) := by omega
    have c5 : ¬ (r.val = n) := by omega
    rw [ite_eq_right c1, dite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5]
  · by_cases h2 : r.val = n
    · have c1 : ¬ (r.val = n + 1 ∧ q = n + 1) := by omega
      have c2 : (r.val = n ∧ q + 1 < n) := ⟨h2, hq⟩
      have c4 : ¬ (r.val = q + 1) := by omega
      rw [ite_eq_right c1, dite_eq_left c2, ite_eq_right c4, ite_eq_left h2]
    · have h3 : r.val < n := by omega
      by_cases h4 : r.val = q + 1
      · have c1 : ¬ (r.val = n + 1 ∧ q = n + 1) := by omega
        have c2 : ¬ (r.val = n ∧ q + 1 < n) := by omega
        have c3 : (r.val < n ∧ q + 1 = r.val) := ⟨h3, h4.symm⟩
        rw [ite_eq_right c1, dite_eq_right c2, ite_eq_left c3, ite_eq_left h4]
      · have c1 : ¬ (r.val = n + 1 ∧ q = n + 1) := by omega
        have c2 : ¬ (r.val = n ∧ q + 1 < n) := by omega
        have c3 : ¬ (r.val < n ∧ q + 1 = r.val) := by omega
        have c5 : ¬ (r.val = n) := h2
        rw [ite_eq_right c1, dite_eq_right c2, ite_eq_right c3, ite_eq_right h4, ite_eq_right c5]

lemma SM_pow_col0 (n : ℕ) (x : Fin n → ℂ) (α : ℂ) (p : ℕ) (hp : 1 ≤ p) :
    ∀ (hpn : p < n) (r : Fin (n + 2)), (SM n x α ^ p) r (I0 n) =
      if r.val = p then 1 else if r.val = n then x ⟨p, hpn⟩ else 0 := by
  induction p, hp using Nat.le_induction with
  | base =>
    intro hpn r
    have hI : I0 n = ⟨0, by omega⟩ := rfl
    rw [pow_one, hI, SM_col_eval n x α 0 hpn r]
  | succ p hp ih =>
    intro hpn r
    have hpn' : p < n := by omega
    rw [pow_succ', Matrix.mul_apply]
    have hne : (⟨p, by omega⟩ : Fin (n + 2)) ≠ In n := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hsum : ∑ k : Fin (n + 2), SM n x α r k * (SM n x α ^ p) k (I0 n) =
        SM n x α r ⟨p, by omega⟩ * (SM n x α ^ p) ⟨p, by omega⟩ (I0 n) +
        SM n x α r (In n) * (SM n x α ^ p) (In n) (I0 n) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({⟨p, by omega⟩, In n} : Finset (Fin (n + 2))))]
      · rw [Finset.sum_pair hne]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [ih hpn']
        have hkp : k.val ≠ p := fun h => hk.1 (Fin.ext h)
        have hkn : k.val ≠ n := fun h => hk.2 (Fin.ext h)
        rw [ite_eq_right hkp, ite_eq_right hkn, mul_zero]
    rw [hsum, SM_col_top]
    simp only [zero_mul, add_zero]
    have ep : (⟨p, by omega⟩ : Fin (n + 2)).val = p := rfl
    have en : (In n).val = n := rfl
    have t1 := ih hpn' ⟨p, by omega⟩
    have t2 := ih hpn' (In n)
    rw [ep] at t1
    rw [en] at t2
    rw [t1, ite_eq_left (rfl : p = p), mul_one]
    exact SM_col_eval n x α p hpn r

lemma SM_pow_n0 (n : ℕ) (x : Fin n → ℂ) (α : ℂ) (hn : 0 < n) (hx0 : x ⟨0, hn⟩ = 0)
    (p : ℕ) (hp : p < n) :
    (SM n x α ^ p) (In n) (I0 n) = x ⟨p, hp⟩ := by
  rcases Nat.eq_zero_or_pos p with rfl | hp1
  · rw [pow_zero, Matrix.one_apply, ite_eq_right (by intro h; have := congrArg Fin.val h; dsimp [In, I0] at this; omega)]
    exact hx0.symm
  · rw [SM_pow_col0 n x α p hp1 hp, ite_eq_right (show (In n).val ≠ p by show n ≠ p; omega),
      ite_eq_left (show (In n).val = n from rfl)]

lemma SM_trace_pow (n : ℕ) (x : Fin n → ℂ) (α : ℂ) (hn : 0 < n) :
    Matrix.trace (SM n x α ^ n) = α ^ n := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply]
  rw [Finset.sum_eq_single (IL n)]
  · exact SM_pow_last n x α n
  · intro r _ hr
    have hr' := val_lt n r
    have hne : r.val ≠ n + 1 := fun h => hr (Fin.ext h)
    exact SM_pow_upper_zero n x α n hn r r (by omega) (by omega) le_rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ne_other (b : Fin 2) : (1 - b) ≠ b := by fin_cases b <;> decide

lemma eq_other_of_ne (b a : Fin 2) (h : a ≠ b) : a = 1 - b := by
  fin_cases b <;> fin_cases a <;> first | rfl | (exact absurd rfl h)

noncomputable def mkA (n : ℕ) (b : Fin 2) (x : Fin n → ℂ) (α : ℂ) : Fin 2 → Mat (n + 2) :=
  fun a => if a = b then Matrix.single (I0 n) (In n) 1 else SM n x α

lemma mkA_b (n : ℕ) (b : Fin 2) (x : Fin n → ℂ) (α : ℂ) :
    mkA n b x α b = Matrix.single (I0 n) (In n) 1 := ite_eq_left rfl

lemma mkA_other (n : ℕ) (b : Fin 2) (x : Fin n → ℂ) (α : ℂ) :
    mkA n b x α (1 - b) = SM n x α := ite_eq_right (ne_other b)

lemma mkA_b_apply (n : ℕ) (b : Fin 2) (x : Fin n → ℂ) (α : ℂ) (r s : Fin (n + 2)) :
    mkA n b x α b r s = if r = I0 n ∧ s = In n then 1 else 0 := by
  rw [mkA_b, Matrix.single_apply]
  by_cases h1 : I0 n = r <;> by_cases h2 : In n = s <;>
    simp_all [eq_comm]

lemma backward (n : ℕ) (hn : 0 < n) (c : (Fin n → Fin 2) → ℂ) (b : Fin 2)
    (hc1 : ∀ w, 0 < gc n hn b w ⟨0, hn⟩ → c w = 0)
    (hc2 : ∀ w, (∃ t, w t = b) → gc n hn b w ⟨0, hn⟩ = 0 → c w = 0 →
      ∃ p, 0 < gc n hn b w p ∧ ¬ ∃ w', (∃ t, w' t = b) ∧ c w' ≠ 0 ∧ 0 < gc n hn b w' p)
    (hc3 : ∀ u v : (Fin n → Fin 2) → ℕ,
      (∀ w, 0 < u w + v w → (∃ t, w t = b) ∧ c w ≠ 0) →
      (∀ p : Fin n, (∑ w, u w * gc n hn b w p) = ∑ w, v w * gc n hn b w p) →
      (∏ w, c w ^ u w) = ∏ w, c w ^ v w) :
    ∃ (d : ℕ) (A : Fin 2 → Mat d) (i j : Fin d) (scale : ℂ),
      i ≠ j ∧ scale ≠ 0 ∧
      (∀ r s, A b r s = if r = i ∧ s = j then scale else 0) ∧
      (∀ w, Matrix.trace (List.ofFn fun k => A (w k)).prod = c w) := by
  obtain ⟨x, hx0, _, hxw⟩ := backward_x n hn c b hc1 hc2 hc3
  set α := croot (c (fun _ => 1 - b)) n with hα
  have hαn : α ^ n = c (fun _ => 1 - b) := croot_pow _ n (by omega)
  refine ⟨n + 2, mkA n b x α, I0 n, In n, 1, ?_, one_ne_zero, mkA_b_apply n b x α, ?_⟩
  · intro h
    have := congrArg Fin.val h
    have e0 : (I0 n).val = 0 := rfl
    have en : (In n).val = n := rfl
    rw [e0, en] at this
    omega
  · intro w
    by_cases hw : ∃ t, w t = b
    · rw [key_trace n hn (mkA n b x α) b (I0 n) (In n) 1 (mkA_b_apply n b x α) w hw, hxw w hw]
      apply Finset.prod_congr rfl
      intro p _
      congr 1
      rw [one_mul, mkA_other]
      exact SM_pow_n0 n x α hn hx0 p.val p.isLt
    · have hconst : w = fun _ => 1 - b := by
        funext k
        apply eq_other_of_ne
        intro h
        exact hw ⟨k, h⟩
      have hprod : (List.ofFn fun k => mkA n b x α (w k)).prod = SM n x α ^ n := by
        have : (fun k => mkA n b x α (w k)) = fun _ : Fin n => SM n x α := by
          funext k
          have : w k ≠ b := fun h => hw ⟨k, h⟩
          rw [eq_other_of_ne b _ this, mkA_other]
        rw [this, List.ofFn_const, List.prod_replicate]
      rw [hprod, SM_trace_pow n x α hn, hαn, hconst]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn c
  dsimp only
  intro hper
  constructor
  · rintro ⟨d, A, b, i, j, scale, hij, hsc, hB, hc⟩
    exact ⟨b, forward n hn c d A b i j scale hij hsc hB hc⟩
  · rintro ⟨b, h1, h2, h3⟩
    obtain ⟨d, A, i, j, scale, hij, hsc, hB, hc⟩ := backward n hn c b h1 h2 h3
    exact ⟨d, A, b, i, j, scale, hij, hsc, hB, hc⟩

